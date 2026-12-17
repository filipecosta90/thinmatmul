import GrowTopCost

/-! Truncating a super-square-root deficit at the total length
preserves the vanishing error, including the integer rounding costs. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border.Grow
open Real Filter Topology

theorem deficit_limit {u : ℝ → ℝ} (hu : Tendsto (fun y => u y/√y) atTop atTop) :
    Tendsto (fun y : ℝ => Real.exp (-((min (u y) y)^2/(65536*y))) +
      42*(Rate.ell y:ℝ)/y) atTop (𝓝 0) ∧ ∀ᶠ y:ℝ in atTop, 4096*√y ≤ min (u y) y := by
  have large (C : ℝ) : ∀ᶠ y:ℝ in atTop, C*√y ≤ min (u y) y := by
    filter_upwards [hu.eventually (eventually_ge_atTop C),eventually_ge_atTop (C^2),
      eventually_gt_atTop (0:ℝ)] with y high low pos
    refine le_min ((le_div_iff₀ (sqrt_pos_of_pos pos)).mp high) ?_
    exact (mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le low) (sqrt_nonneg y)).trans_eq
      (mul_self_sqrt pos.le)
  have diverge : Tendsto (fun y:ℝ => -((min (u y) y)^2/(65536*y))) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    let C := max 1 (-65536*b)
    have cp : 1 ≤ C := le_max_left ..
    filter_upwards [large C,eventually_gt_atTop (0:ℝ)] with y good yp
    have c0 := zero_le_one.trans cp
    have g := pow_le_pow_left₀ (by positivity : 0 ≤ C*√y) good 2
    rw [mul_pow,sq_sqrt yp.le] at g
    have size : -65536*b ≤ C^2 := (le_max_right _ _).trans (by nlinarith)
    change -((min (u y) y)^2/(65536*y)) ≤ b
    rw [neg_le,le_div_iff₀ (by positivity)]
    linarith only [g,mul_le_mul_of_nonneg_right size yp.le]
  have terms : Tendsto (fun y:ℝ => 42*(Rate.ell y:ℝ)/y) atTop (𝓝 0) := by
    have hi := error_in_bits.const_mul 336
    rw [mul_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with y yp
      positivity
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    have yp := zero_lt_one.trans_le hy
    have l : 1 ≤ (Rate.ell y:ℝ) := (log_one yp.le).trans (Nat.le_ceil _)
    have lc : (Rate.ell y:ℝ) ≤ (Rate.ell y:ℝ)^3 := by
      simpa using pow_le_pow_right₀ l (show 1 ≤ 3 by decide)
    rw [←mul_div_assoc]
    refine le_trans ?_ (drop_ceil yp.le (by norm_num : (1:ℝ) ≤ 42) (by norm_num))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lc
      (by norm_num : (0:ℝ) ≤ 42)) yp.le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (sqrt_pos_of_pos yp)
      (show √y ≤ y by nlinarith [sq_sqrt yp.le])
  refine ⟨?_,large 4096⟩
  simpa only [Function.comp_def,zero_add] using (Real.tendsto_exp_atBot.comp diverge).add terms

end ThinMatmul.Border.Grow
end
