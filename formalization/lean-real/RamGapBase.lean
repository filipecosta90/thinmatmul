import RamDeadline
import StraightBasic

/-! Binary penalties for the cutoff and the smaller gap used by the
rounded root. The scale cutoffs are uniform as the width approaches
the thin threshold. -/
set_option autoImplicit false
namespace ThinMatmul.WordRAM.Gap
open Real Cascade
noncomputable section
variable {ε : ℝ}

theorem factor (he : 0 < ε) (hu : ε ≤ 1) :
    2/ε ≤ penalty ε ∧ (2/ε)*logb 2 (2/ε) ≤ penalty ε ∧
    penalty (ε/4) ≤ 24*penalty ε := by
  let x := 2/ε
  have p : 2 ≤ x := (le_div_iff₀ he).mpr (by linarith)
  have xp : 0 < x := by linarith
  have r : 1 ≤ √x := by simpa using sqrt_le_sqrt (show 1 ≤ x by linarith)
  have l : 1 ≤ logb 2 x :=
    (le_logb_iff_rpow_le (by norm_num) xp).mpr (by simpa using p)
  have q : x ≤ x*√x := le_mul_of_one_le_right xp.le r
  have e : 2/(ε/4) = 4*x := by unfold x; ring
  unfold penalty
  rw [e,Real.sqrt_mul (by norm_num), Real.logb_mul (by norm_num) xp.ne']
  change x ≤ x*√x*logb 2 x ∧ x*logb 2 x ≤ x*√x*logb 2 x ∧ _ ≤ 24*(x*√x*logb 2 x)
  refine ⟨q.trans (le_mul_of_one_le_right (by positivity) l),
    mul_le_mul_of_nonneg_right q (by linarith),?_⟩
  have lg : logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,logb_pow]
    norm_num
  rw [lg,show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ x*√x)]

def cutoff (t : ℕ) : ℝ := 32+4*t

theorem window_bound (he : 0 < ε) (hu : ε ≤ 1) (t : ℕ) :
    2*logb 2 (2/((ε/4)*log 2))/(ε/4) ≤ cutoff t*penalty ε ∧
    4*t/ε ≤ cutoff t*penalty ε := by
  have l : 1/2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    linarith
  have lp : 0 < log 2 := by linarith
  have c : 2/((ε/4)*log 2) ≤ 8*(2/ε) := by
    field_simp
    linarith
  have d := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) c
  have lg : logb 2 8 = 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num,logb_pow]
    norm_num
  rw [logb_mul (by norm_num) (by positivity),lg] at d
  obtain ⟨v,w,_⟩ := factor he hu
  have p := penalty_one he hu
  unfold cutoff
  constructor
  · rw [show 2*logb 2 (2/((ε/4)*log 2))/(ε/4) =
        4*(2/ε)*logb 2 (2/((ε/4)*log 2)) by ring]
    linarith only [mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 2/ε), v,w,p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (zero_le_one.trans p)]
  · rw [show 4*(t:ℝ)/ε = 2*t*(2/ε) by ring]
    linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) t),p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (zero_le_one.trans p)]

end
end ThinMatmul.WordRAM.Gap
