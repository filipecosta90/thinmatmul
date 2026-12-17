import GroupRefreshTarget
import Mathlib.Tactic.FinCases

/-! Elementary pointwise bounds for a joint upper tail and the
one-sided lower tail. We track both without conditioning on parity. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {t v a : ℝ}

theorem log_two_window : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have p := log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
  rw [log_inv] at p
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]

theorem half_step (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    t ≤ -logb 2 (1-t) ∧ -logb 2 (1-t) ≤ 4*t := by
  have hp : 0<1-t := by linarith
  have low := log_le_sub_one_of_pos hp
  have high := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,← one_div] at high
  have inv : 1/(1-t) ≤ 1+2*t := (div_le_iff₀ hp).mpr (by nlinarith)
  have pos : 0<log 2 := by linarith [log_two_window.1]
  rw [logb,← neg_div,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> nlinarith [log_two_window.1,log_two_window.2]

private theorem exp_up (hv : 0≤v) (ha : v≤1/2) : exp v ≤ 1+2*v := by
  have l := add_one_le_exp (-v)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at l
  have x : 1 ≤ (1+2*v)*(1-v) := by nlinarith
  exact le_of_mul_le_mul_right (by linarith : exp v*(1-v) ≤ (1+2*v)*(1-v)) (by linarith)

private theorem exp_down (hv : 0≤v) (ha : v≤1) : exp (-v) ≤ 1-v/2 := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp v) (by linarith : 0 ≤ 1-v/2))
  nlinarith

theorem plus_tilt (hv : 0≤v) (ha : v≤8) (low : 0 ≤ a) (high : a ≤ 2) :
    exp (v/64)*a ≤ a + v/16 := by
  have x := mul_le_mul_of_nonneg_right
    (exp_up (by positivity : 0≤v/64) (by linarith)) low
  nlinarith

theorem minus_tilt (hv : 0≤v) (ha : v≤8) (low : 1/2 ≤ a) :
    exp (-(v/8))*a ≤ a - v/32 := by
  have x := mul_le_mul_of_nonneg_right
    (exp_down (by positivity : 0≤v/8) (by linarith)) (show 0≤a by linarith)
  nlinarith

def hit (o j i : Fin 3) : ℝ := if edge o j i then 1 else 0
def highReward (i : Fin 3) : Reward := fun o j t b => (award o j i t b+change o j i b)/64
def lowReward (i : Fin 3) : Reward := fun o j t b => -(award o j i t b/8)

theorem high_step (ht : 0 ≤ t) (hu : t ≤ 1/2) (o j i : Fin 3)
    {x y : ℝ} (hx : 1≤x ∧ x≤2) (hy : 1≤y ∧ y≤2) :
    (1-t)*(exp (highReward i o j t false)*x) + t*(exp (highReward i o j t true)*y)
      ≤ (1-t)*x+t*y+t*hit o j i := by
  by_cases k : edge o j i
  · obtain ⟨h,r⟩ := half_step ht hu
    let s := -logb 2 (1-t)
    have p := plus_tilt (by unfold s;linarith : 0≤2*s) (by unfold s;linarith)
      (by linarith [hx.1] : 0≤x) hx.2
    have q := plus_tilt (by unfold s;linarith : 0≤s+1) (by unfold s;linarith)
      (by linarith [hy.1] : 0≤y) hy.2
    simp [highReward,award,change,hit,k]
    have e := mul_le_mul_of_nonneg_left p (by linarith : 0 ≤ 1-t)
    have f := mul_le_mul_of_nonneg_left q ht
    unfold s at e f
    simp only [mul_neg] at e
    linarith [mul_nonneg ht (ht.trans h)]
  simp [highReward,award,change,hit,k]

theorem low_step (ht : 0 ≤ t) (hu : t ≤ 1/2) (o j i : Fin 3)
    {x y : ℝ} (hx : 1/2≤x) (hy : 1/2≤y) :
    (1-t)*(exp (lowReward i o j t false)*x) + t*(exp (lowReward i o j t true)*y)
      ≤ (1-t)*x+t*y-t*hit o j i/32 := by
  by_cases k : edge o j i
  · obtain ⟨h,r⟩ := half_step ht hu
    let s := -logb 2 (1-t)
    have p := minus_tilt (by unfold s;linarith : 0≤2*s) (by unfold s;linarith) hx
    have q := minus_tilt (by unfold s;linarith : 0≤s) (by unfold s;linarith) hy
    simp [lowReward,award,hit,k]
    have e := mul_le_mul_of_nonneg_left p (by linarith : 0 ≤ 1-t)
    have f := mul_le_mul_of_nonneg_left q ht
    unfold s at e f
    simp only [mul_neg] at e
    linarith [mul_nonneg (by linarith : 0 ≤ 1-t) (ht.trans h)]
  simp [lowReward,award,hit,k]

end ThinMatmul.Border.Refresh
