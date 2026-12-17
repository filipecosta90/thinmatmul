import BorderColumnsLarge

/-! For rounded-up widths, adding one bit to the column exponent
absorbs the ceiling and costs at most one additional bit of log rank. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border
open Real
universe u

theorem columns_ceil (K : Type u) [Field K] (N : ℕ) (hn : 4 ≤ N)
    {β : ℝ} (lo : 1/2 ≤ β) :
    ∃ r : ℕ, Ranked r (multiplication K N N ⌈(N:ℝ)^β⌉₊) ∧
      (r:ℝ) ≤ (N:ℝ)^(1+β+1/(4*β)) *
        2^((4*Global.absolute+1)*(logb 2 (logb 2 N))^2) := by
  let x := logb 2 N
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have nl : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have low : 2 ≤ x := by
    rw [show x = logb 2 N from rfl,le_logb_iff_rpow_le (by norm_num) np,rpow_two]
    norm_num
    exact_mod_cast hn
  have xp : 0 < x := by linarith
  have bp : 0 < β := by linarith
  have extra : (N:ℝ)^(1/x) = 2 := by
    have h : (2:ℝ)^x = N := rpow_logb (by norm_num) (by norm_num) np
    rw [←h,←rpow_mul (by norm_num : (0:ℝ)≤2),mul_one_div,div_self xp.ne',rpow_one]
  have one := one_le_rpow nl bp.le
  have fit : (⌈(N:ℝ)^β⌉₊:ℝ) ≤ (N:ℝ)^(β+1/x) := by
    rw [rpow_add np,extra]
    linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^β)]
  have lift : β ≤ β+1/x := le_add_of_nonneg_right (by positivity)
  obtain ⟨r,rank,price⟩ := columns_le K N (by omega) (lo.trans lift)
    (Nat.ceil_pos.mpr (by positivity)) fit
  have width : 1+(β+1/x)+1/(4*(β+1/x)) ≤ (1+β+1/(4*β))+1/x := by
    linarith only [one_div_le_one_div_of_le (by positivity : 0 < 4*β)
      (mul_le_mul_of_nonneg_left lift (by norm_num : (0:ℝ) ≤ 4))]
  have pos : 0 ≤ logb 2 (2+x) := logb_nonneg (by norm_num) (by linarith)
  have up : logb 2 (2+x) ≤ 2*logb 2 x := by
    have eq : logb 2 (x^2) = 2*logb 2 x := by rw [logb_pow];norm_num
    rw [←eq]
    exact logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
  have lb : 1 ≤ logb 2 x :=
    (le_logb_iff_rpow_le (by norm_num) xp).mpr (by rwa [rpow_one])
  refine ⟨r,rank,price.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le nl width)
    (by positivity)).trans ?_
  rw [rpow_add np,extra,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have merge (u : ℝ) : 2*(2:ℝ)^u = (2:ℝ)^(1+u) := by
    rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one]
  rw [merge]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  change 1+Global.absolute*(logb 2 (2+x))^2 ≤ (4*Global.absolute+1)*(logb 2 x)^2
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos up 2) Global.absolute_pos.le,
    one_le_pow₀ (n:=2) lb]

end ThinMatmul.Border
end
