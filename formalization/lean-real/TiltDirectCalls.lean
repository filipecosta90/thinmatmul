import TiltDirectStreams

/-! Batching appends the same ordered coefficients once per input
array, regardless of the addresses assigned by its environment. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Direct
open Lean.Grind Transpose GroupedRect
open BoundedBank (Allowed)
open Addressed
variable {K I J O L : Type} [Lean.Grind.CommRing K] {ok : K → Prop}
  (A : Safe ok I)

theorem single (D : Network K J O) (X : (I → K) → J → K)
    (ins : ∀ j, A.Has (fun x => X x j)) (safe : Allowed ok D.gates) :
    scalars (A.call D X ins safe).dest.N.gates = scalars A.N.gates ++ scalars D.gates :=
  graft A.N D (fun j => (ins j).val)

theorem many [DecidableEq J] (l : List J) (W : J → ℕ) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W j)
      (fun D => ∀ o, D.Has (fun x => Y x j o)))
    (cs : List K) (step : ∀ j hj B keep,
        scalars (one j hj B keep).dest.N.gates = scalars B.N.gates ++ cs) :
    scalars (A.many l W Y one).dest.N.gates = scalars A.N.gates ++ copies l.length cs := by
  induction l generalizing A with
  | nil => simp [Safe.many]
  | cons j l ih =>
    rw [Safe.many]
    let p := one j List.mem_cons_self A A.self
    have recu := ih p.dest (fun i hi C bc =>
      one i (List.mem_cons_of_mem _ hi) C (Safe.thenKeep p.saves bc))
      (fun _ _ _ _ => step _ _ _ _)
    refine recu.trans ?_
    rw [show scalars p.dest.N.gates = _ from step j List.mem_cons_self A A.self]
    rw [List.length_cons,copies_succ,List.append_assoc]

theorem keep {P : Safe ok I → Type} {j k : ℕ} (h : j = k)
    (b : A.Builds j P) (e : A.Builds j P = A.Builds k P) :
    scalars (e.mp b).dest.N.gates = scalars b.dest.N.gates := by
  subst k
  rfl

theorem repeat_calls [DecidableEq J] (l : List J) (W : ℕ) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W)
      (fun D => ∀ o, D.Has (fun x => Y x j o)))
    (cs : List K) (step : ∀ j hj B keep,
        scalars (one j hj B keep).dest.N.gates = scalars B.N.gates ++ cs) :
    scalars (A.repeatCalls l W Y one).dest.N.gates = scalars A.N.gates ++ copies l.length cs := by
  unfold Safe.repeatCalls
  rw [keep _ (by simp [List.map_const'])]
  exact many A l (fun _ => W) Y one cs step

theorem calls [DecidableEq J] (l : List J) (D : Network K L O) (X : (I → K) → J → L → K)
    (ins : ∀ j ∈ l, ∀ i, A.Has (fun x => X x j i)) (safe : Allowed ok D.gates) :
    scalars (A.calls l D X ins safe).dest.N.gates =
      scalars A.N.gates ++ copies l.length (scalars D.gates) := by
  unfold Safe.calls
  apply repeat_calls
  intro j hj B ab
  exact single B D (fun x => X x j) (fun i => ab _ (ins j hj i)) safe

end ThinMatmul.BudgetTransfer.Flat.Direct
