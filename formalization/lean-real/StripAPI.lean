import BorderHarvest

/-! The rank and width requirements for the initial panel. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Strip
open Real
universe u

def Small (K : Type u) [Field K] (δ y E ν c : ℝ) : Prop :=
  ∀ a b : ℝ, δ*y ≤ a → a ≤ 3*y → δ*y ≤ b → b ≤ 3*y →
  ∃ k r : ℕ, 0 < k ∧ Ranked r (multiplication K ⌈(2:ℝ)^a⌉₊ ⌈(2:ℝ)^b⌉₊ k) ∧
    (r:ℝ) ≤ (1+ν)*2^(a+b) ∧ c*y ≤ logb 2 k ∧ a*b/(a+b)-E ≤ logb 2 k

end ThinMatmul.Border.Strip
