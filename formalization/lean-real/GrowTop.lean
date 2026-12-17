import GrowTopCost
import GrowYield

/-! Convert earned area into all the required output rows.
The pool is rounded up once, before applying the forest. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace ThinMatmul.Border.Grow
open Real Filter
open Fine (size pow left right goal)
universe u
variable {x δ ρ b : ℝ} {K : Type u} [Field K]

theorem forest_at {y U q : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) (hx : 1 ≤ x) (lg : logb 2 x ≤ δ*y)
    (lb : 1/x ≤ b) (ub : b ≤ 1/6) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (q1 : 1 ≤ q) (q2 : q ≤ 2) {d r : ℕ} {V : Box} (rank : Ranked r (matrix K V))
    (paid : (r:ℝ) ≤ (1+1/x)*pow (2*(d:ℝ))) (volume : pow (2*(d:ℝ)) ≤ (V 1:ℝ)*V 2)
    (tiny : 16*(d:ℝ) ≤ y)
    (earn : ∀ J:ℕ, pow (2*y-2*d) ≤ J →
      Earn K V J (size (right ρ y)) (size (goal ρ y + U)) (1/q-b)) :
    ∃ r : ℕ, Ranked r (multiplication K (size (left ρ y)) (size (right ρ y)) (size (goal ρ y + U))) ∧
      (r:ℝ) ≤ (q+64*b)*pow (2*y) := by
  have xp := zero_lt_one.trans_le hx
  have yp : 0 ≤ y := by linarith only [Nat.cast_nonneg (α:=ℝ) d,tiny]
  have qp := zero_lt_one.trans_le q1
  have z : x ≤ pow (2*y-2*d) := by
    have p : logb 2 x ≤ 2*y-2*d := by
      linarith only [lg, mul_le_mul_of_nonneg_right hu yp,tiny,yp]
    exact (Real.logb_le_iff_le_rpow (by norm_num) xp).mp p
  obtain ⟨J,sz,low,cost⟩ := copies hx z lb ub q1 q2
  obtain ⟨rows,issued,areaSaved⟩ := earn J sz
  have cap : (size (left ρ y):ℝ)*(size (right ρ y):ℝ) ≤ (1+1/x)^2*pow (2*y) := by
    have l : logb 2 x ≤ left ρ y :=
      lg.trans (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 2*(1-ρ)) yp)
    have u : logb 2 x ≤ right ρ y :=
      lg.trans (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 2*ρ) yp)
    have s := side xp l
    apply (mul_le_mul s (side xp u) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans s)).trans_eq
    rw [mul_mul_mul_comm,←Fine.prod,←pow_two,show left ρ y+right ρ y=2*y by unfold left right;ring]
  have split : pow (2*y-2*d)*pow (2*(d:ℝ)) = pow (2*y) := by
    rw [←Fine.prod,sub_add_cancel]
  have fill : size (left ρ y) ≤ rows := by
    refine (Nat.cast_le (α:=ℝ)).mp (le_of_mul_le_mul_right (cap.trans (le_trans ?_ areaSaved))
      (Nat.cast_pos.mpr (Fine.side_pos _)))
    unfold area
    rw [←split,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right low (Fine.pos _).le).trans ?_
    have surplus : 0 ≤ (J:ℝ)*(1/q-b) := mul_nonneg (Nat.cast_nonneg _)
      (by linarith only [ub,one_div_le_one_div_of_le qp q2])
    linarith only [mul_le_mul_of_nonneg_left volume surplus]
  have poolRank := rank.prod (show Ranked J (diag K J) from Deg.refl _)
  refine ⟨r*J,(poolRank.transfer issued).transfer (crop K fill le_rfl le_rfl),?_⟩
  rw [Nat.cast_mul,←split]
  linarith only [mul_le_mul_of_nonneg_right paid (Nat.cast_nonneg (α:=ℝ) J),
    mul_le_mul_of_nonneg_right cost (Fine.pos (2*(d:ℝ))).le]

end ThinMatmul.Border.Grow
end
