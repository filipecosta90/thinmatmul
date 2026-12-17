import GapIntegerFloor

/-! The integer budget fits between the real search requirement and
the desired cubic-gap saving. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ThinMatmul.WordRAM.ThinRank
open Real Cascade Filter BudgetTransfer
variable {n A q m : ℕ} {x ε B H : ℝ}

theorem covers (hn : 0 < n) (ha : 0 < A) (half : lg A = 2*x)
    (low : x/(2*n) ≤ q) (area : vol x ≤ A)
    (h : 0 ≤ H) (le : H ≤ m) :
    vol x*(1+H*savingFactor n q) ≤ limit m n A := by
  have rank := (mul_le_mul_of_nonneg_left (discount hn half low)
    (Nat.cast_nonneg A)).trans (allowance_bounds hn ha).1
  have pos : 0 ≤ savingFactor n q := by unfold savingFactor; positivity
  have cost := mul_le_mul le rank (by positivity) (Nat.cast_nonneg m)
  apply (mul_le_mul_of_nonneg_right area (by positivity : 0 ≤ 1+H*savingFactor n q)).trans
  rw [limit,Nat.cast_add,Nat.cast_mul]
  linarith only [cost]

theorem fits (hn : 0 < n) (ha : 0 < A) (half : lg A = 2*x)
    (he : 0 < ε) (hb : 1 ≤ B) (hx : 0 ≤ x) (small : (n:ℝ) ≤ B/ε) :
    (limit m n A : ℝ) ≤ A*(1+4*m*(2:ℝ)^(-(ε^3/savingDen B * x))) := by
  have u := (allowance_bounds hn ha).2.trans
    (mul_le_mul_of_nonneg_left (decay_bound hn half he hb hx small) (by positivity))
  rw [limit,Nat.cast_add,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) m)]

end ThinMatmul.WordRAM.ThinRank
