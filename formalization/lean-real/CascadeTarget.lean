import CascadeBudget
import BoundaryScale

namespace ThinMatmul.Cascade
open ShortListScale BudgetTransfer Real
noncomputable section

/-- The same signed program pays both costs. The floor in q is fixed
before the amount of widening is selected. -/
def Transfer (δ : ℝ) (L : ℕ) : Prop :=
  ∃ A D : ℝ, 1 ≤ A ∧ 0 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ ρ x : ℝ,
    δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
    let q := SharpBoundary.quotient L D n x
    Φ n ≤ q ∧ x/(2*n) ≤ q ∧ (q:ℝ) ≤ x/n ∧
    ∀ M : ℕ, M^2 ≤ n →
      ∃ c : ℕ, 0 < c ∧ ∃ P : Rect ρ x c, P.Correct ∧
        Cost P (wideFactor n q M A) (discount n q M) ∧
        κ ρ*x + 2*κ ρ*M*q - A*q ≤ logb 2 c

end
end ThinMatmul.Cascade
