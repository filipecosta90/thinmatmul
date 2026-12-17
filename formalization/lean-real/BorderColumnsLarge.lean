import BorderColumns

/-! Convert the small-size version of the bound into the unshifted
double logarithm used in the asymptotic statement. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border
open Real
universe u

theorem columns_large (K : Type u) [Field K] (N : ℕ) (hn : 4 ≤ N)
    {β : ℝ} (lo : 1/2 ≤ β) :
    ∃ r : ℕ, Ranked r (multiplication K N N ⌊(N:ℝ)^β⌋₊) ∧
      (r:ℝ) ≤ (N:ℝ)^(1+β+1/(4*β)) * 2^((4*Global.absolute)*(logb 2 (logb 2 N))^2) := by
  obtain ⟨r,rank,price⟩ := columns_bound K N (by omega) lo
  let x := logb 2 N
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have low : 2 ≤ x := by
    rw [show x = logb 2 N from rfl,le_logb_iff_rpow_le (by norm_num) np,rpow_two]
    norm_num
    exact_mod_cast hn
  have xp : 0 < x := by linarith
  have pos : 0 ≤ logb 2 (2+x) := logb_nonneg (by norm_num) (by linarith)
  have up : logb 2 (2+x) ≤ 2 * logb 2 x := by
    have eq : logb 2 (x^2) = 2 * logb 2 x := by rw [logb_pow];norm_num
    rw [←eq]
    exact logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
  refine ⟨r,rank,price.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos up 2) Global.absolute_pos.le).trans_eq
    (by unfold x;ring)

end ThinMatmul.Border
end
