import TiltDirectNetwork
import TiltWideFirst

/-! The direct row count and actual bank cost use the same tilt factor.
Only the input layout and height assumptions of a flat record are used. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

open IntegralPlain SmoothOrders GroupedRect.Combine
open BoundedBank (Allowed)
open Transpose Seed
open private overhead_bound amplify from TiltWideFirst
theorem base_cap (h : a.WideValid n d C M) (p : WideList.Parameters n (Φ n) q t d) :
    max (I*(x*y)) a.s ≤ I*(x*y)*2^(RunLoans.tiltBits n d M+2*Φ n) ∧
    a.preCost ≤ 8*2^(C*Φ n)*2^(C*Φ n) * (I*(x*y)*2^(RunLoans.tiltBits n d M+2*Φ n)) := by
  have sz : n^C ≤ 2^(C*Φ n) := by
    rw [Nat.mul_comm C, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans (Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_right (by decide) p.large)) _
  have pad : a.D ≤ 2^(RunLoans.tiltBits n d M+2*Φ n) := by
    exact_mod_cast (show (a.D:ℝ) ≤ ((2^(RunLoans.tiltBits n d M+2*Φ n):ℕ):ℝ) from h.growth)
  exact overhead_bound h.fits pad (h.fan.trans sz) (h.steps.trans sz) (by simpa only [layout, Schedule.size_fin] using h.pad)

def wide_first (_hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (h : a.WideValid n d C M) (u v : ℕ) :
    {L : Network (E m) (Inputs u v (I^t) (x^t) (y^t))
        (Rows u v (I^t) (x^t) (y^t) (a.s^t)) //
    ((a.s^t:ℕ):ℝ) ≤ area (I^t) (x^t) (y^t) * wideFactor n q M (wideAllowance C) ∧
      GroupedRect.Combine.First (a.wideList t) L ∧ Allowed (fun z => Height (orders m) z (2^(bitCap n C))) L.gates ∧
        (L.cost:ℝ) ≤ (u:ℝ)*v*area (I^t) (x^t) (y^t) * wideFactor n q M (wideAllowance C)} := by
  have hp := p.positive.2.1
  have cap := a.base_cap h p
  have r := wide_raw C hm pos p
  have e : a.s^t ≤ (I*(x*y))^t * 2^(wideBits C n d M t) := by
    have l := (Nat.le_max_right _ _).trans cap.1
    apply (Nat.pow_le_pow_left l t).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by unfold wideBits; omega))
  have val : (((I*(x*y))^t:ℕ):ℝ) = area (I^t) (x^t) (y^t) := by
    simp [area,mul_pow]
  have upper : ((((I*(x*y))^t * 2^(wideBits C n d M t):ℕ)):ℝ) ≤
      area (I^t) (x^t) (y^t) * wideFactor n q M (wideAllowance C) := by
    rw [Nat.cast_mul,val]
    exact mul_le_mul_of_nonneg_left r area_pos
  obtain ⟨L,ok,clean,cost⟩ := a.first_raw (ok := fun z => Height (orders m) z (2^(bitCap n C)))
    h.X h.pad t hp u v
  refine ⟨L,(Nat.cast_le.mpr e).trans upper,ok,clean,?_⟩
  have eq : 2*(C*Φ n) = 2*C*Φ n := (mul_assoc ..).symm
  have b := amplify hp cap.1 cap.2
  rw [eq] at b
  have le : L.cost ≤ u*v * ((I*(x*y))^t * 2^(wideBits C n d M t)) :=
    cost.trans (Nat.mul_le_mul_left _ b)
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc ((u:ℝ)*v)]
  exact mul_le_mul_of_nonneg_left upper (by positivity)

end ThinMatmul.BudgetTransfer.Flat.Data
