import StripAPI

/-! Rounding losses for the row and contraction dimensions of a strip.
The slack covers a single extra coordinate on either dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ThinMatmul.Border.Strip
open Real
variable {z a ν : ℝ}

theorem log_two : logb 2 2 = 1 := by
  rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem slack_bound (hν : (2:ℝ)^(-a) ≤ ν) (u : (2:ℝ)^a ≤ z) : 1 ≤ z*ν := by
  have h := mul_le_mul u hν (by positivity) ((by positivity : 0 ≤ (2:ℝ)^a).trans u)
  rwa [← rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,rpow_zero] at h

theorem down (hν : (2:ℝ)^(-a) ≤ ν) (p : 0 < z) (size : a+1 ≤ logb 2 z) (ha : 0 ≤ a) :
    let k := ⌊z⌋₊
    0 < k ∧ (k:ℝ) ≤ z ∧ z ≤ (k:ℝ)*(1+ν) ∧
      logb 2 z - 1 ≤ logb 2 k ∧ logb 2 k ≤ logb 2 z := by
  let k := ⌊z⌋₊
  have f := (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) p).mp size
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one] at f
  have cover := one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ha
  have lost : z < (k:ℝ)+1 := Nat.lt_floor_add_one z
  have half : z ≤ (k:ℝ)*2 := by linarith
  have eq : (2:ℝ)^a ≤ k := by linarith
  have low : 0 < (k:ℝ) := by linarith
  have high : (k:ℝ) ≤ z := Nat.floor_le p.le
  have one := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) p half
  rw [logb_mul low.ne' (by norm_num),log_two] at one
  refine ⟨by exact_mod_cast low,high,?_,by linarith,logb_le_logb_of_le (by norm_num) low high⟩
  rw [mul_add,mul_one]
  exact lost.le.trans (add_le_add_right (slack_bound hν eq) _)

end ThinMatmul.Border.Strip
