import GrowTopCost

/-! Increasing the precision parameter to a fixed power of the
dimension logarithm preserves the log-cube and rounding budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border.Grow
open Real Filter
open Rate (ell)

theorem precision {a : ℝ} (ha : 1 ≤ a) (δ H : ℝ) (hd : 0<δ) (hp : 1≤H) :
    ∀ᶠ y:ℝ in atTop, let x := y^(a+1)
      1024≤y ∧ y≤x ∧ logb 2 x ≤ δ*y ∧ H*(ell x:ℝ)^3 ≤ √y ∧
      42*(ell x:ℝ)/x ≤ 1/y^a ∧ 1/x ≤ 1/y^a ∧ 0 < logb 2 y := by
  let c := 2*(a+1)+1
  have cp : 1 ≤ c := by unfold c;linarith
  have ap : 0 < a+1 := by linarith
  have hp' := hp.trans (le_max_right 42 H)
  have fee := one_le_mul_of_one_le_of_one_le hp' (one_le_pow₀ (n:=3) cp)
  filter_upwards [eventually_ge_atTop (1024:ℝ),eventual_budget (div_pos hd ap) fee]
    with y hy q
  intro x
  have yp : 0 < y := by linarith
  have ly := logb_pos (by norm_num : (1:ℝ)<2) (show 1<y by linarith)
  have yx : y ≤ x := by
    unfold x
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le q.1 (show 1≤a+1 by linarith)
  have xp := yp.trans_le yx
  have lg : logb 2 x = (a+1)*logb 2 y := logb_rpow_eq_mul_logb_of_pos yp
  have near : logb 2 x ≤ δ*y := by
    have h := q.2.1
    rw [div_mul_eq_mul_div,le_div_iff₀ ap] at h
    rw [lg,mul_comm]
    exact h
  have l : 1 ≤ (ell y:ℝ) := (log_one yp.le).trans (Nat.le_ceil _)
  have hi : (ell x:ℝ) ≤ c*(ell y:ℝ) := by
    have u := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0<2+x)
      (show 2+x ≤ x^2 by nlinarith only [hy,yx])
    rw [logb_pow,lg] at u
    push_cast at u
    have v : logb 2 y ≤ ell y := (logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      yp (show y≤2+y by linarith)).trans (Nat.le_ceil (Rate.h y))
    have w : (ell x:ℝ) < logb 2 (2+x)+1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans (log_one xp.le))
    unfold c
    linarith only [l,u,w,mul_le_mul_of_nonneg_left v ap.le]
  have cube : max 42 H * (ell x:ℝ)^3 ≤ √y := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 3)
      (zero_le_one.trans hp')).trans ?_
    rw [mul_pow,←mul_assoc]
    have h := (div_le_iff₀ (sqrt_pos_of_pos yp)).mp q.2.2.2
    linarith only [h,sqrt_nonneg y]
  have lx : 1 ≤ (ell x:ℝ) := (log_one xp.le).trans (Nat.le_ceil _)
  have cost : 42*(ell x:ℝ) ≤ y := by
    have p : (ell x:ℝ) ≤ (ell x:ℝ)^3 := by
      simpa using pow_le_pow_right₀ lx (show 1 ≤ 3 by decide)
    refine (mul_le_mul (le_max_left 42 H) p (by positivity) (zero_le_one.trans hp')).trans
      (cube.trans ?_)
    nlinarith [sq_sqrt yp.le]
  have eq : x = y*y^a := by unfold x;rw [rpow_add yp,rpow_one,mul_comm]
  have p : 0 < y^a := by positivity
  refine ⟨hy,yx,near,(mul_le_mul_of_nonneg_right (le_max_right 42 H)
    (by positivity : 0≤(ell x:ℝ)^3)).trans cube,?_,?_,ly⟩
  · rw [div_le_div_iff₀ xp p,one_mul]
    exact (mul_le_mul_of_nonneg_right cost p.le).trans_eq eq.symm
  · rw [eq]
    exact one_div_le_one_div_of_le p (le_mul_of_one_le_left p.le q.1)

end ThinMatmul.Border.Grow
end
