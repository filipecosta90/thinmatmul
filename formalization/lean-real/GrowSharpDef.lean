import FineSeed
import RateData

/-! The uniform logarithmic statement before removing the ceiling
on the control parameter. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Grow
open Real Filter
universe u

def Sharp (δ : ℝ) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x:ℝ in atTop,
    ∀ ρ:ℝ, 2*δ ≤ ρ → ρ ≤ 1-2*δ → ∀ (K:Type u) [Field K], ∃ r:ℕ,
      Ranked r (multiplication K (Fine.size (Fine.left ρ x)) (Fine.size (Fine.right ρ x))
        (Fine.size (Fine.goal ρ x))) ∧
      (r:ℝ) ≤ (2+C*(Rate.ell x:ℝ)^3/√x)*Fine.pow (2*x)

end ThinMatmul.Border.Grow
end
