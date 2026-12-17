import FieldShapes
import UniformShapeTime
import UniformCostRate

/-! Before the logarithmic gap test succeeds, use the priced
integer compiler at the actual exponent of the middle dimension.
This phase does not need to pack multiple lanes in a word. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.WordRAM.Uniform
open Real Filter Cascade Aspect
variable {A B X U V R M ε x : ℝ} {C n d e f p r w L t : ℕ}
variable {T : Mesh.Tariff}

open Mesh.Field

theorem exact_side (hn : 0<n) (A : ℝ) :
    Aspect.side (A*logb 2 n) = ⌈(n:ℝ)^A⌉₊ := by
  rw [Aspect.side,mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

noncomputable def envelope (M x : ℝ) := 2 + M*(logb 2 x/x)^(2/5:ℝ)

theorem envelope_le (hm : 0 ≤ M) (hx : 2 ≤ x) : envelope M x ≤ 2+M := by
  have h₀ : 0 ≤ x := by linarith
  have l : logb 2 x ≤ x :=
    (logb_le_logb_of_le (by norm_num) (by linarith : 0 < x)
      (show x ≤ 2+x by linarith)).trans (Aspect.log_le hx)
  have f : (logb 2 x/x)^(2/5:ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) h₀)
      ((div_le_one (by linarith : 0<x)).mpr l) (by norm_num)
  unfold envelope
  linarith [mul_le_mul_of_nonneg_left f hm]

end ThinMatmul.WordRAM.Uniform
