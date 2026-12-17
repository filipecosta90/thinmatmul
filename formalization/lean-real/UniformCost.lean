import GapScale

/-! Transition between the uniform finite-size overhead and the
below-threshold penalty. Taking fifth powers removes all fractional
exponents from the comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.WordRAM.Uniform
open Real Cascade
noncomputable section
variable {U ε x y c : ℝ}

def tariff (U : ℝ) := U + |logb 2 (U/log 2)| + 4

theorem transport (hu : 0<U) (hy : 2≤y) (hx : 2≤x)
    (fit : x ≤ U*(y*√y*logb 2 y)*y) :
    logb 2 x ≤ tariff U*logb 2 y := by
  have h : 1≤y := by linarith
  have hp : 0<y := by linarith
  have h₂ : (0:ℝ)<log 2 := log_pos (by norm_num)
  have sy : √y ≤ y := by
    apply le_of_sq_le_sq _ hp.le
    rw [sq_sqrt hp.le]
    nlinarith
  have ln : 1≤logb 2 y :=
    (le_logb_iff_rpow_le (by norm_num) hp).mpr (by simpa using hy)
  have ls : logb 2 y ≤ y/log 2 :=
    div_le_div_of_nonneg_right ((log_le_sub_one_of_pos hp).trans (by linarith)) h₂.le
  have big : x ≤ (U/log 2)*y^4 :=
    fit.trans (calc U * (y * √y * logb 2 y) * y ≤ U * (y * y * (y/log 2)) * y := by
                       have : 0 ≤ logb 2 y := by linarith
                       gcongr
                    _ = _ := by ring)
  have e := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0<x) big
  rw [logb_mul (by positivity) (by positivity),logb_pow] at e
  unfold tariff
  push_cast at e
  have hq := (le_abs_self (logb 2 (U/log 2))).trans
    (le_mul_of_one_le_right (abs_nonneg _) ln)
  nlinarith only [e,hq,mul_nonneg hu.le (zero_le_one.trans ln)]

theorem fifth (hx : 0<x) (hy : 0≤y) :
    (x*(y/x)^(2/5:ℝ))^5 = x^3*y^2 := by
  have h : ((y/x)^(2/5:ℝ))^5 = (y/x)^2 := by
    rw [←Real.rpow_natCast _ 5,←Real.rpow_mul (by positivity)]
    norm_num
  rw [mul_pow,h]
  field_simp

theorem transfer (hc : 0<c) (hy : 2≤y) (hx : 2≤x)
    (fit : x ≤ c*(y*√y*logb 2 y)*y)
    (bits : logb 2 x ≤ c*logb 2 y) :
    x*(logb 2 x/x)^(2/5:ℝ) + logb 2 x ≤ 2*c*(y*√y*logb 2 y) := by
  let P := y*√y*logb 2 y
  have hp : 0<y := by linarith
  have x₀ : 0<x := by linarith
  have lo : 0 ≤ logb 2 x := logb_nonneg (by norm_num) (by linarith)
  have lt : 0 ≤ logb 2 y := logb_nonneg (by norm_num) (by linarith)
  have pp : 0≤P := by unfold P; positivity
  have h₀ : 1 ≤ y := by linarith
  have h₁ : 1 ≤ √y := by simpa using Real.sqrt_le_sqrt h₀
  have log : logb 2 x ≤ c*P := bits.trans
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left lt (one_le_mul_of_one_le_of_one_le h₀ h₁)) hc.le)
  have curve : x*(logb 2 x/x)^(2/5:ℝ) ≤ c*P := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (by positivity)
    rw [fifth x₀ lo]
    have eq : P^2 = y^3*(logb 2 y)^2 := by
      unfold P
      rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
      ring
    calc
      x^3*(logb 2 x)^2 ≤ (c*P*y)^3 * (c*logb 2 y)^2 := by
        exact mul_le_mul (pow_le_pow_left₀ x₀.le fit 3) (pow_le_pow_left₀ lo bits 2)
          (sq_nonneg _) (by positivity)
      _ = c^5*P^3*(y^3*(logb 2 y)^2) := by ring
      _ = (c*P)^5 := by rw [←eq];ring
  change _ ≤ 2*c*P
  linarith

theorem transition (U : ℝ) (hu : 0<U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε x : ℝ, 0<ε → ε≤1 → 2≤x → x ≤ U*penalty ε/ε →
      x*(Real.logb 2 x/x)^(2/5:ℝ)+Real.logb 2 x ≤ B*penalty ε := by
  have small : U ≤ tariff U := by unfold tariff;linarith [abs_nonneg (logb 2 (U/log 2))]
  have pos := hu.trans_le small
  refine ⟨2*tariff U,by positivity,?_⟩
  intro ε x he h₁ hx h
  have hy : 2 ≤ 2/ε := (le_div_iff₀ he).mpr (by linarith)
  have hp : 0 ≤ penalty ε := zero_le_one.trans (penalty_one he h₁)
  have fit : x ≤ U*penalty ε*(2/ε) := by
    apply h.trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hu.le hp]) he.le
  exact transfer pos hy hx (fit.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small hp) (by positivity))) (transport hu hy hx fit)

end

end ThinMatmul.WordRAM.Uniform
