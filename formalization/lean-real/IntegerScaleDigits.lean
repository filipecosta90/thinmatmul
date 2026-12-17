import IntegerScaleSelection

/-! Preserve the leading product count for non-powers of two. The area
is exact. Extra precision in the side ratio ensures that each rounded
side still covers the requested dimension. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Real Cascade
variable {W d f k : ℕ}

def precision (W : ℕ) := 4*W
def digits (W d : ℕ) := (d^precision W).log2

noncomputable section
def bits (d : ℕ) := logb 2 (d:ℝ)
def radius (W : ℕ) := bits W/2
def aspect (W f : ℕ) := bits f / bits W

theorem area (p : 0 < W) : vol (radius W) = W := by
  rw [radius,vol,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),bits]
  exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem digits_spec (W : ℕ) (p : 0 < d) :
    (digits W d:ℝ) ≤ precision W*bits d ∧
    precision W*bits d < (digits W d:ℝ)+1 := by
  have e : 2*radius (d^precision W) = precision W*bits d := by
    rw [radius,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),bits,bits,Nat.cast_pow,Real.logb_pow]
  rw [←e,digits]
  have z : 0 < d^precision W := by positivity
  refine ⟨(log2_of_volume (area z) z _).mp le_rfl,?_⟩
  have h := not_le.mp (mt (log2_of_volume (area z) z ((d^precision W).log2+1)).mpr
    (Nat.not_succ_le_self _))
  simpa only [Nat.cast_add,Nat.cast_one] using h

theorem bits_nonneg (p : 0 < d) : 0 ≤ bits d :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ d by omega))

theorem bits_large (p : 2 ≤ W) : 1 ≤ bits W := by
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast (show 0 < W by omega) : (0:ℝ)<W)).mpr
  simpa using (show (2:ℝ) ≤ W by exact_mod_cast p)

theorem bits_sum (hd : 0 < d) (hf : 0 < f) :
    bits (d*f) = bits d + bits f := by
  unfold bits
  rw [Nat.cast_mul,Real.logb_mul (by positivity) (by positivity)]

theorem side_cover {t : ℝ} (hd : 0 < d) (h : ((bits d - t)*d:ℝ) < 1) :
    d ≤ ⌈(2:ℝ)^t⌉₊ := by
  by_cases e : d = 1
  · rw [e]
    exact Nat.ceil_pos.mpr (by positivity)
  have a : 1 < d := by omega
  have b : 0 < (d-1:ℕ) := by omega
  have p : (1:ℝ) < d := by exact_mod_cast a
  have q : (0:ℝ) < d := by positivity
  have r : 0 < ((d-1:ℕ):ℝ) := by positivity
  have lb := Real.one_sub_inv_le_log_of_pos (div_pos q r)
  rw [inv_div,Real.log_div q.ne' r.ne'] at lb
  have lower : 1/(d:ℝ) ≤ Real.log d - Real.log ((d-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hd,Nat.cast_one] at lb ⊢
    exact (show 1/(d:ℝ) = 1-((d:ℝ)-1)/d by field_simp;ring).le.trans lb
  have upper : Real.log 2 ≤ 1 := by
    have m := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have cmp : 1/(d:ℝ) ≤ bits d - bits (d-1) := by
    rw [bits,bits,Real.logb,Real.logb,←sub_div,
      le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
    exact (mul_le_of_le_one_right (by positivity) upper).trans lower
  have lt : bits (d-1) < t := by linarith only [cmp,(lt_div_iff₀ q).mpr h]
  have le := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) r).mp lt
  exact Nat.le_of_pred_lt (Nat.lt_ceil.mpr le)

end
end ThinMatmul.IntegerScale
