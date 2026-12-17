import UniformEarlyField
import UniformGapField
/-! Use a common coefficient for the two phases, absorbing
the decision cost in the packed target. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.WordRAM.Uniform
open Real Filter Cascade Aspect
variable {A B X U V R M ε x : ℝ} {C n d e f p r w L t : ℕ}
variable {T : Mesh.Tariff}

variable {S q Z F : ℝ}

theorem spend (he : 0<ε) (top : ε ≤ 1) (hr : 0≤R)
    (le : S ≤ R) (hz : 0≤Z) (fee : F ≤ Z) :
    F + 2^(S*penalty ε)*Z ≤ 2^((R+1)*penalty ε)*Z := by
  have gap := penalty_one he top
  have pos : 0 ≤ penalty ε := by linarith
  have base := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (mul_nonneg hr pos)
  have f := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (mul_le_mul_of_nonneg_right le pos)
  calc
    _ ≤ (2:ℝ)^(R*penalty ε)*Z + 2^(R*penalty ε)*Z :=
      add_le_add (fee.trans (le_mul_of_one_le_left hz base)) (mul_le_mul_of_nonneg_right f hz)
    _ = 2^(R*penalty ε+1)*Z := by
      rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)) hz

theorem top (ab : A+B=2) (small : ε ≤ A*B/2) : ε ≤ 1 := by
  nlinarith [sq_nonneg (A-B)]

theorem square (hn : 0<n) :
    (n:ℝ)^2 = 2^(2*logb 2 (n:ℝ)) := by
  rw [mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity),Real.rpow_two]

noncomputable def Area (A B : ℝ) (n : ℕ) := (⌈(n:ℝ)^A⌉₊:ℝ)*⌈(n:ℝ)^B⌉₊

theorem space (hn : 0<n) (hx : 2 ≤ logb 2 n) (ab : A+B=2) (hq : 1 ≤ q)
    (hF : F ≤ (n:ℝ)^2 / logb 2 n) :
    F ≤ Area A B n * q / logb 2 n ∧
    0 ≤ Area A B n * q / logb 2 n ∧ F ≤ Area A B n := by
  have hp : 0 < q := by linarith
  have xp : 0 < logb 2 n := by linarith
  have df : (n:ℝ)^2 ≤ Area A B n := (square hn).le.trans (pow_area hn ab)
  have le := div_le_self (by positivity : 0 ≤ (n:ℝ)^2) (show 1 ≤ logb 2 n by linarith)
  exact ⟨hF.trans (div_le_div_of_nonneg_right
    (df.trans (le_mul_of_one_le_right (by unfold Area; positivity) hq)) xp.le),
    by unfold Area;positivity,hF.trans (le.trans df)⟩

theorem paid_packed (hn : 0<n) (hx : 2 ≤ logb 2 n) (ab : A+B=2) (hq : 1 ≤ q)
    (early : Z ≤ 2^(S*penalty ε)*(2^(2*logb 2 (n:ℝ))*q/logb 2 n)) :
    Z ≤ 2^(S*penalty ε)*(Area A B n*q/logb 2 n) := by
  have xp : 0 < logb 2 n := by linarith
  have hp : 0 < q := by linarith
  exact early.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_area hn ab) hp.le) xp.le)
      (by positivity))

end ThinMatmul.WordRAM.Uniform
