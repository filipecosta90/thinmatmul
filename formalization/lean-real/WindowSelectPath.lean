import WindowSelectTicket

/-! All selectors on a clock path. Forgetting the charged component
recovers exactly the old sequence of stored slips. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
namespace ThinMatmul.LiveCap.Inventory.Meter
open PackedBranch (Job Shapes Dots Group Plan Pooled Pools)
open PackedFourier (Chain Ticket loan)
open ChainRows (Occurs)
open Computed.Storage (returned_compiled)
open BudgetTransfer (Packed)
open Cascade.Compile (Poly)
variable {m n d s k N L : ℕ} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive} {x : Pools} {A B : Shapes k}
    {bs : List (List Job)} {ts : List Ticket} {v : Slip × ℕ}

attribute [local csimp] returned_compiled
variable (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)

def group : {bs : List (List Job)} → {V : Dots} → {F G : Shapes s} →
    Group s (n^50) bs V F G → List (Slip × ℕ)
  | _,_,_,_,.done => []
  | _,_,_,_,.step q _ ok tail => measured hm hn z q ok :: group tail

def path : {ts : List Ticket} → {F G : Shapes s} → Chain s n ts F G → List (Slip × ℕ)
  | _,_,_,.done => []
  | _,_,_,.step _ _ g tail => group hm hn z g ++ path tail

theorem group_eq (g : Group s (n^50) bs V F G) :
    (group hm hn z g).map Prod.fst = ledger hm hn z g := by
  induction g with
  | done => rfl
  | step q _ ok tail ih => rw [group,List.map_cons,ih,measured_eq,ledger]

theorem path_eq (c : Chain s n ts F G) :
    (path hm hn z c).map Prod.fst = logPath hm hn z c := by
  induction c with
  | done => rfl
  | step π e g tail ih => rw [path,List.map_append,group_eq,ih,logPath]

theorem group_hit (g : Group s (n^50) bs V F G) (mem : v ∈ group hm hn z g) :
    ∃ (jobs : List Job) (U W : Shapes s) (D : Dots) (x : Pools) (q : Plan s jobs U W)
      (ok : Pooled jobs (n^50) D x) (before after : List (List Job)),
      AtBlock q ok g before after ∧ v = measured hm hn z q ok := by
  induction g with
  | done => contradiction
  | step p x fit r ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,_,_,_,_,p,fit,_,_,.head _,rfl⟩
    obtain ⟨_,_,_,_,_,q,ok,_,_,hit,e⟩ := ih mem
    exact ⟨_,_,_,_,_,q,ok,_,_,.next p x fit r hit,e⟩

theorem path_hit (c : Chain s n ts F G) (mem : v ∈ path hm hn z c) :
    ∃ (k : ℕ) (bs : List (List Job)) (U W : Shapes k)
      (g : Group k (n^50) bs (loan k n) U W), Occurs g c ∧ v ∈ group hm hn z g := by
  induction c with
  | done => contradiction
  | step π e g tail ih =>
    rcases List.mem_append.mp mem with hg|ht
    · exact ⟨_,_,_,_,g,.head π e tail,hg⟩
    obtain ⟨_,_,_,_,g',seen,w⟩ := ih ht
    exact ⟨_,_,_,_,g',.next π e g tail seen,w⟩

variable {z hn} {plain : Bool}

theorem path_bound (b : Packed L (Adaptive.traces hn d z) plain)
    (good : Timed z b.path.built.path) (room : 2^(n*d) ≤ N)
    (hit : v ∈ path hm hn z b.path.built.path) :
    v.2 ≤ limit N ∧ v.1.code.isSome := by
  obtain ⟨_,_,_,_,g,seen,here⟩ := path_hit hm hn z _ hit
  obtain ⟨_,_,_,_,_,q,ok,_,_,mem,rfl⟩ := group_hit hm hn z g here
  obtain ⟨u,_,_,mark⟩ := timed_site b good seen mem
  obtain ⟨_,_,cap,_,_,_,_,has,_⟩ := ticket_checked hm u mark ok room
  exact ⟨cap,has⟩

def pathCap (N : ℕ) := 4*(8*N)*(2*(8*N))*limit (8*N)

theorem pathCap_poly : Poly pathCap := by
  have t := (Poly.constant 8).mul Poly.linear
  have per : Poly (fun N => limit (8*N)) := by
    obtain ⟨k,h⟩ := limit_poly
    obtain ⟨j,hj⟩ := (t.add (Poly.constant 2)).power k
    exact ⟨j,fun N => (h (8*N)).trans (hj N)⟩
  exact (((Poly.constant _).mul t).mul ((Poly.constant _).mul t)).mul per

theorem path_total (b : Packed L (Adaptive.traces hn d z) plain)
    (good : Timed z b.path.built.path) (room : 2^(n*d) ≤ 8*N) :
    ((path hm hn z b.path.built.path).map Prod.snd).sum ≤ pathCap N := by
  let l := path hm hn z b.path.built.path
  have sum : (l.map Prod.snd).sum ≤ l.length * limit (8*N) := by
    refine List.sum_le_length_nsmul _ (limit (8*N)) (fun k hk => ?_) |>.trans ?_
    · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hk
      exact (path_bound hm b good room mem).1
    rw [List.length_map,smul_eq_mul]
  have dn : n*d ≤ 8*N := Nat.lt_two_pow_self.le.trans room
  have h : 0 < n := by omega
  have hd : 0 < d := (Nat.mul_pos (Nat.mul_pos h (Nat.two_pow_pos _))
    (Population.ell_pos n)).trans_le b.path.built.hd
  have length : l.length ≤ 4*d*(2*n) := by
    rw [← List.length_map Prod.fst,show l.map Prod.fst = _ from path_eq hm hn z b.path.built.path]
    exact BudgetTransfer.Flat.length_path hm hn z b.path
  refine sum.trans (Nat.mul_le_mul_right _ (length.trans ?_))
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left d h).trans dn))
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right n hd).trans dn))

end ThinMatmul.LiveCap.Inventory.Meter
