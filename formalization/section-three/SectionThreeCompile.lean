import SectionThreeRead
import ThinMatmul.GroupedRectBank

/-! Route the original entries and all decoded extra forms to their
addresses in the first map of a single grid. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.SectionThree
open Polynomial GroupedRect Transpose Finset
open FiniteFormula (Grid grid)
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {b k R H d g q : ℕ} {L η c W : ℝ}

theorem Short.compile (s : Short K b k R H d g q L η c W) (t : ℕ)
    (build : ∀ (I : Type) (A : Bank K I) (X : (I → K) → Fin t → Word d (b^2) → K),
      (∀ n z, A.Has (fun x => X x n z)) →
      A.Builds (t * (b^d*b^d) * (8*⌈W⌉₊))
        (fun F => ∀ (n : Fin t) (i : Fin (extras R (b^2) d g q H)), F.Has (fun x =>
          let v := (Expansion.slot R (b^2) d g q H).symm i
          (s.formula.bank.read g v.1.val (fun z => C (X x n z))).coeff v.2.val))) :
    ∃ J : Network K (Grid t 1 × Grid (b^d) (b^d))
        (Grid t 1 × Expansion.Address b R d g q H),
      J.cost ≤ t * (b^d * b^d) * (1 + 8*⌈W⌉₊) ∧
      ∀ x i z, J.eval x (i,z) =
        ScanCircuit.dot (grid _ _).entries s.formula.plan.first z (fun j => x (i,j)) := by
  let I := Grid t 1 × Grid (b^d) (b^d)
  let O := Grid t 1 × Expansion.Address b R d g q H
  let inputs : Schedule I := ⟨univ.toList,fun _ => by simp⟩
  let outputs : Schedule O := ⟨univ.toList,fun _ => by simp⟩
  have nd : inputs.entries.Nodup := nodup_toList _
  let A := Bank.start K inputs nd
  let X (x : I → K) (n : Fin t) (z : Word d (b^2)) :=
    x ((n,0),Expansion.coords d (squareIndex b) z)
  obtain ⟨F,cost,keep,get⟩ := build I A X (fun _ _ => Bank.initial K inputs nd _)
  let Y (x : I → K) (o : O) :=
    ScanCircuit.dot (grid _ _).entries s.formula.plan.first o.2 (fun j => x (o.1,j))
  have res (o : O) : F.Has (fun x => Y x o) := by
    rcases o with ⟨⟨n,h⟩,z|z⟩
    · simp only [Y,s.formula.plan_ordinary z]
      exact keep _ (Bank.initial K inputs nd _)
    · rw [Subsingleton.elim h (0 : Fin 1)]
      obtain ⟨r,hr⟩ := get n z
      refine ⟨r,fun x => (hr x).trans ?_⟩
      simp only [Y,X,Factors.read_eq,s.formula.plan_extra]
  obtain ⟨J,price,ev⟩ := Bank.finish outputs (nodup_toList _) Y res
  refine ⟨J,?_,?_⟩
  · have base : A.N.cost = t * (b^d * b^d) := by
      simp only [A,Bank.start_cost,inputs,Schedule.size,length_toList,card_univ,I,Grid,
        Fintype.card_prod,Fintype.card_fin,Nat.mul_one]
    rw [price,Nat.mul_add,Nat.mul_one]
    exact cost.trans (by rw [base])
  · intro x i z
    rw [ev]

end
end ThinMatmul.SectionThree
