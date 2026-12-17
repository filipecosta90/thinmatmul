import ThinMatmul.ReaderPolicyStop

/-!
# Padding the list of batches without padding the convolution

A vacant output slot is a size-zero batch with a forced
exchange set. Padding by such slots gives a bijection of ranked
histories, preserves packed integers, and inserts just the indicated
empty lists in the policy execution.
-/
namespace ThinMatmul.ReaderPolicy
open PackedHistory

def vacant (leg : Fin 3) : Batch := ⟨0,0,Nat.le_refl _,leg⟩

inductive Padding : List Batch → List Batch → Type
  | nil : Padding [] []
  | keep {l l'} (b : Batch) (p : Padding l l') : Padding (b::l) (b::l')
  | skip {l l'} (leg : Fin 3) (p : Padding l l') : Padding l (vacant leg::l')

namespace Padding
variable {R : Type} {B : Nat} {l l' : List Batch} {b : Batch}

def removing : (bs : List Batch) → Padding (bs.filter (fun b => decide (0 < b.s))) bs
  | [] => .nil
  | b::bs => by
    have ih := removing bs
    by_cases pos : 0 < b.s
    · rw [List.filter_cons,ite_eq_left (decide_eq_true pos)]
      exact .keep b ih
    · have eq : b = vacant b.held := by
        obtain ⟨s,k,fit,leg⟩ := b
        change ¬0 < s at pos
        obtain rfl : s = 0 := by omega
        obtain rfl : k = 0 := by omega
        rfl
      rw [List.filter_cons,ite_eq_right (by simpa using pos),eq]
      exact .skip _ ih

def only (leg : Fin 3) : Rank (vacant leg) := ⟨0,Nat.zero_lt_one⟩

theorem forced (leg : Fin 3) (r : Rank (vacant leg)) : r = only leg := by
  have h : r.val < 1 := r.isLt
  exact Fin.ext (show r.val = 0 by omega)

def inactive (leg : Fin 3) : Active R (vacant leg) := ⟨[],List.nodup_nil,rfl⟩

def policy : {l l' : List Batch} → Padding l l' → Policy R l → Policy R l'
  | _,_,.nil,_ => ()
  | _,_,.keep _ p,(A,next) => (A,fun v => policy p (next v))
  | _,_,.skip leg p,P => (inactive leg,fun _ => policy p P)

def lift : {l l' : List Batch} → Padding l l' → History l → History l'
  | _,_,.nil,_ => ()
  | _,_,.keep _ p,(r,w) => (r,lift p w)
  | _,_,.skip leg p,w => (only leg,lift p w)

def forget : {l l' : List Batch} → Padding l l' → History l' → History l
  | _,_,.nil,_ => ()
  | _,_,.keep _ p,(r,w) => (r,forget p w)
  | _,_,.skip _ p,(_,w) => forget p w

def sets : {l l' : List Batch} → Padding l l' → List (List R) → List (List R)
  | _,_,.nil,_ => []
  | _,_,.keep _ p,v::vs => v::sets p vs
  | _,_,.keep _ _,[] => []
  | _,_,.skip _ p,vs => []::sets p vs

/-- Position of the j-th nonempty batch. -/
def time : {l l' : List Batch} → Padding l l' → Nat → Nat
  | _,_,.nil,j => j
  | _,_,.keep _ _,0 => 0
  | _,_,.keep _ p,j+1 => time p j+1
  | _,_,.skip _ p,j => time p j+1

variable (p : Padding l l')

theorem left (w : History l) : p.forget (p.lift w) = w := by
  induction p with
  | nil => cases w; rfl
  | keep b p ih =>
    obtain ⟨r,w⟩ := w
    exact Prod.ext rfl (ih w)
  | skip leg p ih => exact ih w

theorem right (w : History l') : p.lift (p.forget w) = w := by
  induction p with
  | nil => cases w; rfl
  | keep b p ih =>
    obtain ⟨r,w⟩ := w
    exact Prod.ext rfl (ih w)
  | skip leg p ih =>
    obtain ⟨r,w⟩ := w
    exact Prod.ext (forced leg r).symm (ih w)

theorem injective : Function.Injective p.lift :=
  fun x y e => (p.left x).symm.trans ((congrArg p.forget e).trans (p.left y))

theorem execute_lift (P : Policy R l) (w : History l) :
    execute (p.policy P) (p.lift w) = p.sets (execute P w) := by
  induction p with
  | nil => rfl
  | keep b p ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    exact congrArg (A.exchange r :: ·) (ih (P (A.exchange r)) w)
  | skip leg p ih => exact congrArg ([] :: ·) (ih P w)

theorem time_mono (i j : Nat) (lt : i < j) : p.time i < p.time j := by
  induction p generalizing i j with
  | nil => exact lt
  | keep b p ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact Nat.succ_pos _
      | succ i => exact Nat.succ_lt_succ (ih _ _ (Nat.lt_of_succ_lt_succ lt))
  | skip leg p ih => exact Nat.succ_lt_succ (ih i j lt)

theorem time_end : p.time l.length = l'.length := by
  induction p with
  | nil => rfl
  | keep _ _ ih | skip _ _ ih => exact congrArg Nat.succ ih

theorem survivors (P : Policy R l) (w : History l) (j : Nat) :
    (execute (p.policy P) (p.lift w))[p.time j]? = (execute P w)[j]? := by
  induction p generalizing j with
  | nil => rfl
  | keep b p ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    cases j with
    | zero => rfl
    | succ j => exact ih (P (A.exchange r)) w j
  | skip leg p ih => exact ih P w j

theorem stream_lift (B : Nat) (w : History l) :
    stream B (p.lift w) = stream B w := by
  induction p with
  | nil => rfl
  | keep b p ih =>
    obtain ⟨r,w⟩ := w
    rw [lift,stream,stream,ih]
  | skip leg p ih =>
    funext a i
    simp only [lift,stream,ih,chunk,width,vacant,first,Nat.not_lt_zero,and_false,
      ↓reduceIte,List.nil_append]

theorem numbers_lift (B : Nat) (z : PackedHistory.Columns) (w : History l) :
    numbers B z (p.lift w) = numbers B z w := by
  unfold numbers
  rw [p.stream_lift]

include p in
theorem lengths_eq (B : Nat) (a : Fin 3) (i : Nat) :
    lengths B l' a i = lengths B l a i := by
  induction p with
  | nil => rfl
  | keep b p ih =>
    unfold lengths at *
    rw [List.countP_cons,List.countP_cons,ih]
  | skip leg p ih =>
    unfold lengths at *
    rw [List.countP_cons,ih]
    simp only [width,vacant,first,Nat.not_lt_zero,and_false,
      decide_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero]

include p in
theorem decoder (B : Nat) (X : Nat → Int) (b : Batch) :
    decode B X b l' = decode B X b l := by
  unfold decode column
  simp only [p.lengths_eq]

theorem decode_idle (hb : 4 ≤ B) (X : Nat → Int) (leg : Fin 3) (bs : List Batch) :
    decode B X (vacant leg) bs = some (only leg) := by
  apply (rank_iff hb _ _).mpr
  intro i hi
  exact False.elim (Nat.not_lt_zero i hi)

end Padding
end ThinMatmul.ReaderPolicy

namespace ThinMatmul.ReaderPolicy.Padding
open PackedHistory
variable {R : Type} {B : Nat} {l l' : List Batch} (p : Padding l l')

theorem matches_iff (hb : 4 ≤ B) (a : Fin 3) (X : Nat → Int) (x y : Bits R)
    (P : Policy R l) (w : History l) (u v : Nat)
    (same : ∀ i, x (u + p.time i) = y (v+i)) :
    Matches a (decode B X) x (p.policy P) (p.lift w) u ↔
      Matches a (decode B X) y P w v := by
  induction p generalizing u v with
  | nil => exact Iff.rfl
  | keep b p ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    have here : x u = y v := same 0
    have later : ∀ i, x (u+1+p.time i) = y (v+1+i) := by
      intro i
      rw [show u+1+p.time i = u+(p.time i+1) by omega,show v+1+i = v+(i+1) by omega]
      exact same (i+1)
    rw [policy,lift,Matches,Matches,p.decoder,here,
      ih (P (A.exchange r)) w _ _ later]
  | skip leg p ih =>
    have later : ∀ i, x (u+1+p.time i) = y (v+i) := by
      intro i
      rw [show u+1+p.time i = u+(p.time i+1) by omega]
      exact same i
    rw [policy,lift,Matches,ih _ _ _ _ later]
    exact ⟨fun e => e.2.2,fun e =>
      ⟨fun _ => decode_idle hb X _ _,fun _ z hz => (List.not_mem_nil hz).elim,e⟩⟩

theorem restore (hb : 4 ≤ B) (a : Fin 3) (X : Nat → Int) (x : Bits R)
    (P : Policy R l) (w : History l) :
    Matches a (decode B X) x (p.policy P) (p.lift w) 0 ↔
      Matches a (decode B X) (fun i => x (p.time i)) P w 0 :=
  p.matches_iff hb a X _ _ _ _ _ _ (fun i => by simp)

theorem recover_padding (hb : 4 ≤ B) (a : Fin 3) (X : Nat → Int) (x : Bits R)
    (P : Policy R l) :
    recover a (decode B X) x (p.policy P) 0 =
      (recover a (decode B X) (fun i => x (p.time i)) P 0).map p.sets := by
  cases e : recover a (decode B X) (fun i => x (p.time i)) P 0 with
  | some vs =>
    obtain ⟨w,h,rfl⟩ := (recover_iff _ _ _ _ _ _).mp e
    rw [recover_exact _ _ _ _ _ _ ((p.restore hb a X x P w).mpr h),
      p.execute_lift,Option.map_some]
  | none =>
    cases h : recover a (decode B X) x (p.policy P) 0 with
    | none => rfl
    | some vs =>
      obtain ⟨v,m,_⟩ := (recover_iff _ _ _ _ _ _).mp h
      have ok : Matches a (decode B X) x (p.policy P) (p.lift (p.forget v)) 0 :=
        by rw [p.right]; exact m
      have good := recover_exact _ _ _ _ _ _ ((p.restore hb a X x P _).mp ok)
      rw [e] at good; contradiction

include p in
theorem fits_padding (fit : fits B l) : fits B l' := by
  induction p with
  | nil => exact fit
  | keep b p ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · exact fit _ List.mem_cons_self
    · exact ih (fun c hc => fit c (List.mem_cons_of_mem _ hc)) a mem
  | skip leg p ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · exact Nat.zero_le _
    · exact ih fit a mem

theorem copies_eq [DecidableEq R] (hb : 4 ≤ B) (fit : fits B l) (P : Policy R l)
    (Y : Integers) (x : Triple (History l)) :
    copies B (p.policy P) empty Y (fun a => p.lift (x a)) = copies B P empty Y x := by
  have fst := separation hb (p.fits_padding fit) (p.policy P) Y (fun a => p.lift (x a))
  have snd := separation hb fit P Y x
  by_cases h : Aligned x
  · exact (fst.1 (fun a b => congrArg p.lift (h a b))).trans (snd.1 h).symm
  · exact (fst.2 (fun e => h (fun a b => p.injective (e a b)))).trans (snd.2 h).symm

end ThinMatmul.ReaderPolicy.Padding
