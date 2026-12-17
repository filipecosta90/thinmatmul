import TiltWideList

/-! A single exact tilt term for the full tensor power. The coefficient of
M² is unchanged by rounding the depth or repeating the packing. -/

set_option autoImplicit false

namespace ThinMatmul.BudgetTransfer
open ShortListScale
open RunLoans (tiltBits tiltBits_bounds)
noncomputable section
variable {n q t d M C : ℕ}

theorem wide_count (p : WideList.Parameters n (Φ n) q t d) :
    (t:ℝ)*Φ n ≤ Φ n + (q:ℝ)/n := by
  have hn := p.positive.1
  have ht := p.positive.2.1
  have top : (t-1)*n^5 ≤ q := by rw [p.power]; exact Scaling.loss (Nat.pow_pos hn) _
  have cap : Φ n*n ≤ n^5 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by omega : Φ n ≤ 2*Φ n) p.small)
  have h := Nat.le_trans (Nat.mul_le_mul_left (t-1) cap) top
  have b : (((t-1:ℕ):ℝ) * ((Φ n:ℝ)*n)) ≤ q := by exact_mod_cast h
  rw [Nat.cast_sub ht,Nat.cast_one] at b
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0:ℝ) < n)]
  linarith

def wideBits (C n d M t : ℕ) :=
  5 + t + 2*C*Φ n + (tiltBits n d M + 2*Φ n)*t

theorem wide_bits_le (C : ℕ) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) :
    (wideBits C n d M t:ℝ) ≤
      2*(M:ℝ)^2*q/n + wideAllowance C*((Φ n:ℝ)+M*(q:ℝ)/n) := by
  have hp := p.positive.1
  have hn : 0 < (n:ℝ) := by positivity
  have flux : 1 ≤ (Φ n:ℝ) := by exact_mod_cast (show 1 ≤ Φ n from hp.trans_le p.large)
  have m : (M:ℝ)^2 ≤ n := by exact_mod_cast hm
  have mp : (1:ℝ) ≤ M := by exact_mod_cast pos
  have pay : (q:ℝ)/n ≤ (M:ℝ)*q/n :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) mp) hn.le
  obtain ⟨_,_,l,u,sz,_⟩ := p.shapes
  have count : (t:ℝ) ≤ 2*((M:ℝ)*q/n) := by
    rw [← mul_div_assoc,le_div_iff₀ hn]
    have tt : (t:ℝ)*n ≤ 2*q := by exact_mod_cast sz
    linarith [mul_le_mul_of_nonneg_right mp (Nat.cast_nonneg (α:=ℝ) q)]
  have tr : 0 ≤ (d:ℝ)*t-q := sub_nonneg.mpr (by exact_mod_cast l)
  have tt : (d:ℝ)*t ≤ q+(t:ℝ) := by exact_mod_cast u.le
  have mm : 2*((M:ℝ)^2+18*M) ≤ 38*n := by nlinarith
  have loss : 2*(d:ℝ)/n*((M:ℝ)^2+18*M)*t ≤
      2*(M:ℝ)^2*q/n + 36*((M:ℝ)*q/n) + 38*t := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right mm tr,mul_le_mul_of_nonneg_left tt hn.le]
  have debt := mul_le_mul_of_nonneg_right (tiltBits_bounds hp d M).2 (Nat.cast_nonneg (α:=ℝ) t)
  have spare : 0 ≤ (C:ℝ) * (Φ n+(M:ℝ)*q/n) := by positivity
  unfold wideBits wideAllowance
  push_cast
  linarith only [loss,debt,wide_count p,flux,count,pay,spare,
    show 0 ≤ (M:ℝ)*q/n by positivity, show 0 ≤ (C:ℝ)*(M*(q:ℝ)/n) by positivity]

theorem wide_raw (C : ℕ) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) :
    ((2^(wideBits C n d M t):ℕ):ℝ) ≤ wideFactor n q M (wideAllowance C) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,wideFactor]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (wide_bits_le C hm pos p)

end
end ThinMatmul.BudgetTransfer
