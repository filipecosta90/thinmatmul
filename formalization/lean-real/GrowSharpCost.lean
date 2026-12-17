import GrowSharpDef
import StripNumerics
import BorderTiles
import StraightBasic

/-! Direct multiplication handles the bounded range. The large-range
bound loses a factor of at most eight on removing the ceiling. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ThinMatmul.Border.Grow
open Real Filter Topology
universe u
variable {x A X C : ℝ}

theorem log_one (p : 0 ≤ x) : 1 ≤ Rate.h x := Strip.log_two.symm.le.trans
  (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (show 2 ≤ 2+x by linarith))

theorem drop_ceil (p : 0 ≤ x) (ha : 1 ≤ A) (cap : 8*A ≤ C) :
    A*(Rate.ell x:ℝ)^3/√x ≤ C*Rate.h x^3/√x := by
  have h := log_one p
  have t : (Rate.ell x:ℝ) ≤ 2*Rate.h x := by
    unfold Rate.ell
    linarith only [h,Nat.ceil_lt_add_one (zero_le_one.trans h)]
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) t 3)
    (zero_le_one.trans ha)
  have s := mul_le_mul_of_nonneg_right cap (pow_nonneg (zero_le_one.trans h) 3)
  linarith only [u,s]

def directCost (X : ℝ) := (Fine.size (2*X):ℝ)^3 * √X

theorem direct_at (K : Type u) [Field K] {a b c : ℝ}
    (lo : 1 ≤ x) (small : x ≤ X) (cap : directCost X ≤ C)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) :
    ∃ r : ℕ, Ranked r (multiplication K (Fine.size (a*x)) (Fine.size (b*x)) (Fine.size (c*x))) ∧
      (r:ℝ) ≤ (2+C*Rate.h x^3/√x)*Fine.pow (2*x) := by
  let m := Fine.size (2*X)
  obtain ⟨P,ok,prod,_⟩ := Straight.direct m m m
  have fine {e : ℝ} (he : e ≤ 2) : Fine.size (e*x) ≤ m := Nat.ceil_mono (Fine.mono
    ((mul_le_mul_of_nonneg_right he (zero_le_one.trans lo)).trans (by linarith)))
  have h := (exact_terms (Cascade.decompose K ok)).ranked
  refine ⟨P.products,h.transfer (crop K (fine ha) (fine hb) (fine hc)),?_⟩
  have xp : 0 < x := by linarith
  have p : 0 ≤ C := (show 0 ≤ directCost X by unfold directCost; positivity).trans cap
  have g := log_one xp.le
  have gz : 0 ≤ Rate.h x := zero_le_one.trans g
  have scale : 1 ≤ Rate.h x^3 := one_le_pow₀ g
  have err : (m:ℝ)^3 ≤ C*Rate.h x^3/√x := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt small) (by positivity : 0 ≤ (m:ℝ)^3)).trans
      (cap.trans (le_mul_of_one_le_right p scale))
  rw [prod]
  push_cast
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Fine.unit (show 0 ≤ 2*x by positivity)))
  linarith only [err]

theorem error_in_bits : Tendsto (fun x : ℝ => Rate.h x^3/√x) atTop (𝓝 0) := by
  have small := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have lim := small.const_mul ((2/log 2)^3)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have p := zero_le_one.trans (log_one hx)
    positivity
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have xp : 0 < x := by linarith
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have high : Rate.h x ≤ 2/log 2*log x := by
    have l : 2+x ≤ x^2 := by nlinarith
    have e := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) l
    rw [logb_pow] at e
    push_cast at e
    exact e.trans_eq (by rw [Real.logb];ring)
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (log_one xp.le)) high 3) (sqrt_nonneg x)).trans_eq ?_
  rw [mul_pow,mul_div_assoc,sqrt_eq_rpow]
  norm_num

theorem error_tendsto (C : ℝ) : Tendsto
    (fun N : ℝ => C*Rate.h (logb 2 N)^3/√(logb 2 N)) atTop (𝓝 0) := by
  have h := (error_in_bits.comp (tendsto_logb_atTop (by norm_num : (1:ℝ)<2))).const_mul C
  simpa only [Function.comp_def,mul_zero,mul_div_assoc] using h

end ThinMatmul.Border.Grow
end
