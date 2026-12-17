import WindowSelectRead

/-! The charged selector uses one rank fan per visited node.
Its total is bounded in terms of the same rank product as the stored
plan, with additional nonbranching passes at window boundaries. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 24000
namespace ThinMatmul.LiveCap.Inventory.Meter
open PackedBranch (Job Shapes Dots Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open Adaptive (cfg)
open SingleRun (ranks)
open Population (ell)
open Cascade.Compile (Poly)
variable {m n d s H N : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}

def quote (s n : ℕ) (jobs : List Job) (l : List ℕ) :=
  setup s n jobs l + charge s jobs (sheets n l)

def priceCap (N : ℕ) :=
  64*(1+N+N+N^20)*(2*N+1)*(N+1) + ceiling (2*N) (N^20+2*N) (N^2048)

theorem priceCap_poly : Poly priceCap := by
  have n := Poly.linear
  have c := Poly.constant
  have a := (c 2).mul n
  have first := (((c 64).mul ((((c 1).add n).add n).add (n.power 20))).mul (a.add (c 1))).mul
    (n.add (c 1))
  have h := (c 128).add ((c 6).mul a)
  have l := (c 16).add ((c 8).mul a)
  exact first.add ((((n.power 20).add a).mul (h.add l)).mul (n.power 2048))

theorem actual_sizes (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) (room : 2^(n*d) ≤ N) :
    n ≤ N ∧ s ≤ 2*N ∧ u.chunk.length ≤ N ∧ jobs.length+1 ≤ N^20 ∧
    (sheets n u.chunk).length ≤ 2*N ∧ ranks (jobs.map Job.batch) ≤ N^2048 := by
  have hd : 0 < d := Nat.pos_of_mul_pos_left (u.hs.trans_le u.narrow)
  have h : 0 < n := (by have := u.hn; omega)
  have dn := (Nat.le_mul_of_pos_left d h).trans (Nat.lt_two_pow_self.le.trans room)
  have nn := (Nat.le_mul_of_pos_right n hd).trans (Nat.lt_two_pow_self.le.trans room)
  have le := Population.ell_pos n
  have e := (BlockVariance.parameters u.hn).2
  have en : ell n ≤ N :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (e.1.trans (e.2.trans nn))
  have sn := u.short.2.trans (e.1.trans (e.2.trans nn))
  refine ⟨nn,u.narrow.trans (Nat.mul_le_mul_left _ dn),sn,
    (u.few_plus mark).trans (Nat.pow_le_pow_left nn _),?_,?_⟩
  · rw [sheets_length,windows]
    have l := (Nat.le_mul_of_pos_right _ le).trans (BlockVariance.parts_count le u.chunk)
    omega
  · refine (leaves q mark.stable).trans (le_trans ?_ (Nat.pow_le_pow_left room _))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have := u.product mark
      have := u.scale_bound
      omega)

theorem quote_le (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (room : 2^(n*d) ≤ N) : quote s n jobs u.chunk ≤ priceCap N := by
  obtain ⟨nn,ss,cc,jj,ll,rr⟩ := actual_sizes u mark room
  have j : jobs.length ≤ N^20 := by omega
  unfold quote priceCap
  refine Nat.add_le_add ?_ ?_
  · unfold setup;gcongr
  · cases w : sheets n u.chunk with
    | nil =>
      have npos : 0 < N := by have := u.hn;omega
      rw [charge,ceiling]
      exact Nat.mul_pos (Nat.mul_pos (Nat.add_pos_left (Nat.pow_pos npos) _)
        (Nat.add_pos_left (Nat.add_pos_left (by decide : 0 < 128) _) _)) (Nat.pow_pos npos)
    | cons r rs =>
      rw [w,List.length_cons] at ll
      rw [charge]
      refine (amount_le ..).trans ?_
      have a : jobs.length+rs.length+1 ≤ N^20+2*N := by omega
      unfold ceiling inspect link
      gcongr

theorem choose_paid (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) {x : Pools} (ok : Pooled jobs (n^50) V x)
    (room : 2^(n*d) ≤ N) :
    (choose hm u.hn z q V (n^50)).2 = quote s n jobs u.chunk ∧
    (choose hm u.hn z q V (n^50)).2 ≤ priceCap N := by
  obtain ⟨_,_,eq,_⟩ := ticket_exact hm u mark ok room
  have ht : (choose hm u.hn z q V (n^50)).1.isSome := by
    rw [choose_eq hm u.hn z q (Nat.pow_pos (by have := u.hn; omega)) ok,eq]
    rfl
  have e := choose_price hm u mark _ ht
  exact ⟨e,e.le.trans (quote_le u mark room)⟩

end ThinMatmul.LiveCap.Inventory.Meter
