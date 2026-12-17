import FixedGapPrice
import RamGapRate

/-! Exponential rates with the original gap as argument. -/
set_option autoImplicit false
namespace ThinMatmul.WordRAM
open Real Cascade Filter
open Gap (Controlled)
namespace FixedGap
noncomputable section

def upper (R : ℝ) (ε : ℝ) := ⌈(2:ℝ)^(R*penalty (ε/4))⌉₊

theorem upper_price {R : ℝ} (hR : 1 ≤ R) : Controlled (upper R) := by
  apply Gap.Controlled.rounded (show 0 ≤ R*24 by linarith)
  intro ε p h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Gap.factor p h).2.2 (by linarith)

theorem factory {R : ℝ} (hR : 1 ≤ R) (t C : ℕ) :
    Controlled (fun ε => factoryRate t C (upper R ε) 1) :=
  ((upper_price hR).root t C _).mul (Gap.Controlled.fixed 4)

theorem factory_mono {R ε : ℝ} {D : ℕ} (h : (D:ℝ) ≤ (2:ℝ)^(R*penalty (ε/4))) (t C : ℕ) :
    factoryRate t C D 1 ≤ factoryRate t C (upper R ε) 1 := by
  have a : D ≤ upper R ε := Nat.cast_le (α:=ℝ) |>.mp (h.trans (Nat.le_ceil _))
  exact Nat.mul_le_mul_right 4 (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ a) t))) _)

theorem small {A B ε : ℝ} (sum : A+B=2) (fit : ε ≤ A*B/2) : ε ≤ 1 := by
  nlinarith [sq_nonneg (A-B)]

end
end FixedGap
end ThinMatmul.WordRAM
