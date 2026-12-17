import GrowSharpCost

/-! A square-root shift with a logarithmic factor makes the exceptional
mass smaller than any prescribed inverse power. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ThinMatmul.Border.Grow
open Real Filter Topology

theorem power_tail {a : ℝ} (ha : 1 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      let u := C*√(y*Rate.h y)
      1 ≤ √y ∧ 4096*√y ≤ u ∧ u ≤ y ∧
      Real.exp (-(u^2/(65536*y))) ≤ 1/y^a ∧ 1/y^a+1/y^a ≤ 1/6 := by
  let C := 8192*(a+1)
  have low : 4096 ≤ C := by unfold C;linarith
  have cp : 0 < C := by linarith
  have high : 65536*a ≤ C^2 := by unfold C;nlinarith [sq_nonneg a]
  refine ⟨C,cp,?_⟩
  have lim := error_in_bits.const_mul (C^2)
  rw [mul_zero] at lim
  filter_upwards [eventually_ge_atTop (12:ℝ),lim.eventually (gt_mem_nhds zero_lt_one)]
    with y hy small
  intro u
  have yp : 0 < y := by linarith
  have y1 : 1 ≤ y := by linarith
  have h := log_one yp.le
  have hp := zero_lt_one.trans_le h
  have sq : u^2 = C^2*(y*Rate.h y) := by
    unfold u
    rw [mul_pow,sq_sqrt (by positivity)]
  refine ⟨by simpa using sqrt_le_sqrt y1,
    mul_le_mul low (sqrt_le_sqrt (le_mul_of_one_le_right yp.le h)) (sqrt_nonneg _) cp.le,
    ?_,?_,?_⟩
  · have sm : C^2*Rate.h y^3 ≤ √y := by
      rw [← div_le_one (by positivity : 0 < √y),mul_div_assoc]
      exact small.le
    have ub : C^2*Rate.h y ≤ y :=
      (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide : 3 ≠ (0:ℕ))) (sq_nonneg C)).trans
        (sm.trans (by nlinarith [sq_sqrt yp.le]))
    nlinarith only [sq,mul_le_mul_of_nonneg_right ub yp.le,yp]
  · have loglow : log y ≤ Rate.h y := by
      rw [Rate.h,Real.logb,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
      have ln : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      exact (mul_le_of_le_one_right (log_nonneg y1) ln).trans (log_le_log yp (by linarith))
    have e := mul_le_mul high loglow (log_nonneg y1) (sq_nonneg C)
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_rpow yp,
      le_div_iff₀ (by positivity)]
    linarith only [sq,mul_le_mul_of_nonneg_right e yp.le]
  · have big : 12 ≤ y^a := hy.trans (by simpa using rpow_le_rpow_of_exponent_le y1 ha)
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 12) big]

end ThinMatmul.Border.Grow
end
