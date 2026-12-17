import FixedGapScale

/-! Once the size exceeds the rate, the address width does not depend
on the gap. This also leaves more than four lane widths in a word. -/
set_option autoImplicit false
namespace ThinMatmul.WordRAM.FixedGap
open Real Filter Cascade
variable {A B τ : ℝ} {N C d f h k L : ℕ}

noncomputable def words (A B : ℝ) (C : ℕ) :=
  wordScale (windowRatio B) A B C (expBits (windowRatio B) 1)

theorem four (A B : ℝ) (C : ℕ) : 4 ≤ words A B C := by unfold words wordScale;omega

theorem address (win : Window N B τ d f h) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (row : d ≤ ⌈(N:ℝ)^A⌉₊) (col : f ≤ ⌈(N:ℝ)^B⌉₊)
    (limit : k ≤ L*(d*f)) (large : L+1024 < N) (C : ℕ) :
    Space N (windowRatio B) C h d f k (words A B C) := by
  let R := windowRatio B
  have base := address_bound win ha hb row col (le_refl (expBits R 1 * (d*f))) C
  refine ⟨base.room,?_,base.lower,base.upper⟩
  have area := Nat.mul_le_mul (row.trans (exp_capacity win.hn win.hl ha))
    (col.trans (exp_capacity win.hn win.hl hb))
  rw [← pow_add,← add_mul] at area
  have big : L+1024 < 2^(expBits R 1*h) :=
    large.trans_le ((show N ≤ ⌈(N:ℝ)^(1:ℝ)⌉₊ by simp).trans
      (exp_capacity win.hn win.hl zero_le_one))
  refine (Nat.add_le_add_right limit (1024*(d*f))).trans_lt ?_
  rw [← add_mul]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ area)
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right big (Nat.two_pow_pos _))
  rw [← pow_add,← add_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by unfold words wordScale R;omega))

end ThinMatmul.WordRAM.FixedGap
