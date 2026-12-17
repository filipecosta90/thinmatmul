import BorderPairBudget

/-! Bound the multiplicative loss across all groups in a root. -/
set_option autoImplicit false
namespace ThinMatmul.Border.Global
variable {x : ℝ}

theorem retained (k : ℕ) (h : x ≤ 1) :
    1 - (k:ℝ)*x ≤ (1-x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    exact le_trans (by nlinarith [show 0 ≤ (k:ℝ)*x^2 by positivity])
      (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h))

end ThinMatmul.Border.Global
