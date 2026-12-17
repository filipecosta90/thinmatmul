import StraightSourceDebitBase

/-! Structural coverage over the dependent register bank. Old ports
stay available after every insert. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ThinMatmul.SourceDebit
open Lean.Grind Transpose ScanCircuit GroupedRect PacketRecovery Addressed
open BoundedBank (Allowed)
universe w
variable {K : Type w} [CommRing K] {ok : K → Prop} {I J O T R S L : Type}
variable (A : Safe ok I)

def ready := compact A.N

theorem call (D : Network K J O) (X : (I → K) → J → K)
    (ins : ∀ j, A.Has (fun x => X x j)) (safe : Allowed ok D.gates)
    (start : ready A) (small : compact D) :
    ready (A.call D X ins safe).dest :=
  graft start small (fun j => (ins j).val)

theorem many [DecidableEq J] (l : List J) (W : J → Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W j)
      (fun D => ∀ o, D.Has (fun x => Y x j o)))
    (start : ready A)
    (step : ∀ j hj B keep, ready B → ready (one j hj B keep).dest) :
    ready (A.many l W Y one).dest := by
  induction l generalizing A with
  | nil => rw [Safe.many]; exact start
  | cons j l ih =>
    rw [Safe.many]
    let p := one j List.mem_cons_self A A.self
    exact ih p.dest (fun i hi C bc =>
      one i (List.mem_cons_of_mem _ hi) C (Safe.thenKeep p.saves bc))
      (step _ _ _ _ start) (fun _ _ _ _ => step _ _ _ _)

theorem kept {P : Safe ok I → Type} {j k : Nat} (h : j = k)
    (b : A.Builds j P) (e : A.Builds j P = A.Builds k P) (v : ready b.dest) :
    ready (e.mp b).dest := by
  subst k
  exact v

theorem repeated [DecidableEq J] (l : List J) (W : Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W)
      (fun D => ∀ o, D.Has (fun x => Y x j o)))
    (start : ready A)
    (step : ∀ j hj B keep, ready B → ready (one j hj B keep).dest) :
    ready (A.repeatCalls l W Y one).dest := by
  unfold Safe.repeatCalls
  apply kept
  · simp [List.map_const',List.sum_replicate_nat]
  exact many A l (fun _ => W) Y one start step

theorem calls [DecidableEq J] (l : List J) (D : Network K L O) (X : (I → K) → J → L → K)
    (ins : ∀ j ∈ l, ∀ i, A.Has (fun x => X x j i)) (safe : Allowed ok D.gates)
    (start : ready A) (small : compact D) :
    ready (A.calls l D X ins safe).dest := by
  unfold Safe.calls
  apply repeated _ _ _ _ _ start
  intro j hj B ab hb
  exact call B D (fun x => X x j) (fun i => ab _ (ins j hj i)) safe hb small

theorem adder (c : Adder J L) (X : (I → K) → L → K)
    (ins : ∀ i, A.Has (fun x => X x i)) (start : ready A) :
    ready (A.adder c X ins).dest := by
  induction c generalizing A with
  | finish f => rw [Safe.adder]; exact start
  | step i j c ih =>
    rw [Safe.adder]
    apply ih
    apply call _ _ _ _ _ start
    · exact Nat.le_refl 0
    exact fun _ _ h => False.elim (List.not_mem_nil h)

end ThinMatmul.SourceDebit
