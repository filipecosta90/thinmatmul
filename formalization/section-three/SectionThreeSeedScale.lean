import SectionThreeSeedBase

/-! The panel has d = ⌈x^(2/3)⌉ bits per side. This is sublinear in x,
and dominates every constant multiple of √x times the cube of the
mesh logarithm. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
noncomputable section
namespace ThinMatmul.Border.Grow.One
open Real Filter
open Rate (ell)

def panel (x : ℝ) := ⌈x^(2/3 : ℝ)⌉₊
def intervals (x : ℝ) := ⌊x-4*panel x⌋₊
def groupSize (x : ℝ) := ⌈√x⌉₊

theorem panel_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, (panel x : ℝ) ≤ a*x := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).eventually
      (eventually_ge_atTop (2/a))] with x hx high
  have xp := zero_lt_one.trans_le hx
  have e : (panel x:ℝ) ≤ 2*x^(2/3:ℝ) := by
    unfold panel
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^(2/3:ℝ)),
      one_le_rpow hx (by norm_num : (0:ℝ) ≤ 2/3)]
  refine e.trans ((mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp high)
    (by positivity : 0 ≤ x^(2/3:ℝ))).trans_eq ?_)
  rw [mul_comm _ a,mul_assoc,← Real.rpow_add xp]
  norm_num

theorem panel_large (A : ℝ) (ha : 0 < A) :
    ∀ᶠ x : ℝ in atTop, A * (√x*(ell x:ℝ)^3) ≤ panel x := by
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have small := ((isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/6)).const_mul_left
    (A*(4/log 2)^3)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop (2:ℝ),small] with x hx cost
  have xp : 0 < x := by linarith
  have lo : 1 ≤ Rate.h x := log_one xp.le
  have h : Rate.h x ≤ 2/log 2*log x := by
    have upper : 2+x ≤ x^2 := by nlinarith
    have step := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) upper
    rw [logb_pow] at step
    push_cast at step
    exact step.trans_eq (by rw [Real.logb];ring)
  have l : (ell x:ℝ) ≤ 4/log 2*log x := by
    unfold ell
    rw [show (4:ℝ)/log 2*log x = 2*(2/log 2*log x) by ring]
    linarith only [lo,h,Nat.ceil_lt_add_one (zero_le_one.trans lo)]
  have v : A * (ell x:ℝ)^3 ≤ x^(1/6:ℝ) := by
    have high := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) l 3) ha.le
    rw [mul_pow,←mul_assoc] at high
    have lx := log_nonneg (by linarith : 1≤x)
    simp only [Real.norm_eq_abs,one_mul] at cost
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at cost
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at cost
    exact high.trans cost
  refine le_trans ?_ (Nat.le_ceil (x^(2/3:ℝ)))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left v (sqrt_nonneg x)).trans_eq ?_
  rw [sqrt_eq_rpow,← Real.rpow_add xp]
  norm_num

end ThinMatmul.Border.Grow.One
end
