import RunAreaTotal

/-! Converting the X loss in natural logarithms to an integer bit
budget. Only the lower-order M term uses the coarse log(2) ≥ 1/2. -/

set_option autoImplicit false

namespace ThinMatmul.RunLoans
open Real ShortListScale
noncomputable section
variable {n d M : ℕ}

def tiltBits (n d M : ℕ) :=
  20000*Φ n + (2*d*(M^2+18*M)+n-1)/n

private theorem ceil_bound (hn : 0 < n) (L : ℕ) :
    (L:ℝ)/n ≤ ((L+n-1)/n:ℕ) ∧ (((L+n-1)/n:ℕ):ℝ) ≤ (L:ℝ)/n+1 := by
  have a := Nat.div_add_mod (L+n-1) n
  have b := Nat.mod_lt (L+n-1) hn
  have h : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ h]
  constructor
  · rw [mul_comm]
    exact_mod_cast (by omega : L ≤ n*((L+n-1)/n))
  · rw [← div_self h.ne',← add_div,le_div_iff₀ h,mul_comm]
    exact_mod_cast (by omega : n*((L+n-1)/n) ≤ L+n)

theorem tiltBits_bounds (hn : 0 < n) (d M : ℕ) :
    let b := 20000*(Φ n:ℝ) + 2*d/n*((M:ℝ)^2+18*M)
    b ≤ (tiltBits n d M:ℝ) ∧ (tiltBits n d M:ℝ) ≤ b + 1 := by
  obtain ⟨l,u⟩ := ceil_bound hn (2*d*(M^2+18*M))
  dsimp only [tiltBits]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  push_cast at l u
  rw [div_mul_eq_mul_div]
  constructor <;> linarith

theorem tilt_price (hn : 0 < n) (d M : ℕ) :
    10000*(Φ n:ℝ) + 2*(d:ℝ)/n*((M:ℝ)^2*log 2 + 9*M) ≤ (tiltBits n d M:ℝ)*log 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tiltBits_bounds hn d M).1
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  have h := mul_le_mul_of_nonneg_left half_log
    (show 0 ≤ 20000*(Φ n:ℝ) + 2*d/n*(18*(M:ℝ)) by positivity)
  linarith only [h]

end
end ThinMatmul.RunLoans
