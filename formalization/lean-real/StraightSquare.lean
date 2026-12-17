import StraightRates

namespace ThinMatmul.Aspect
open Real (logb)
noncomputable section

private theorem log_bound (u : ℝ) (h : 0 < u) : logb 2 u ≤ 2*u := by
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
  have half : 1/2 ≤ Real.log 2 := by
    have v := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at v
    linarith
  nlinarith [Real.log_le_sub_one_of_pos h]

theorem square_cutoff {B ε L : ℝ} (b : 1 ≤ B) (ep : 0 < ε) (es : ε ≤ 1/2)
    (small : B ≤ 1/ε)
    (big : 32*B^(5/2:ℝ)*ε^(-5/2:ℝ)*logb 2 (1/ε) ≤ L) :
    4 ≤ L ∧ B*(logb 2 L/L)^(2/5:ℝ) ≤ ε := by
  let u := 1/ε
  have hu : 2 ≤ u := (le_div_iff₀ ep).mpr (by linarith)
  have hp : 0 < u := by linarith
  have hB : 0 < B := by linarith
  have lg := log_ge hu
  let y := 4*(B*u)^(5/2:ℝ)
  have lo : 4 ≤ y := by
    have h : 1 ≤ B*u := one_le_mul_of_one_le_of_one_le b (by linarith)
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow h (by norm_num))
  have yp : 0 < y := by linarith
  have high : 8*y*logb 2 u ≤ L := by
    have neg : ε^(-5/2:ℝ) = u^(5/2:ℝ) := by
      rw [show (-5/2:ℝ) = -(5/2:ℝ) by ring,Real.rpow_neg ep.le]
      unfold u
      rw [one_div,Real.inv_rpow ep.le]
    rw [neg] at big
    change 32*B^(5/2:ℝ)*u^(5/2:ℝ)*logb 2 u ≤ L at big
    unfold y
    rw [Real.mul_rpow hB.le hp.le]
    linarith
  have large : 4 ≤ L := by nlinarith
  have lp : 0 < L := by linarith
  have yy : logb 2 y ≤ 7*logb 2 u := by
    have e : logb 2 4 = 2 := by
      rw [show (4:ℝ) = 2^(2:ℝ) by norm_num,Real.logb_rpow (by norm_num) (by norm_num)]
    unfold y
    rw [Real.logb_mul (by norm_num) (by positivity),e,Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_mul hB.ne' hp.ne']
    linarith [Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hB (show B ≤ u from small)]
  have bound : y*logb 2 L ≤ 4*L := by
    have q := log_bound (L/y) (by positivity)
    rw [Real.logb_div lp.ne' yp.ne',← mul_div_assoc,le_div_iff₀ yp] at q
    nlinarith [mul_le_mul_of_nonneg_left yy yp.le]
  have ratio : logb 2 L/L ≤ 1/((B*u)^(5/2:ℝ)) := by
    rw [div_le_div_iff₀ lp (by positivity)]
    unfold y at bound
    linarith
  refine ⟨large, (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) lp.le) ratio
    (by norm_num : (0:ℝ) ≤ 2/5)) hB.le).trans_eq ?_⟩
  rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_mul (by positivity)]
  norm_num
  unfold u
  field_simp

end
end ThinMatmul.Aspect
