import BudgetTransfer

/-! Scalar bookkeeping for the grouped substitution. S discounts only
the extra rows and product error. It is one for a widened first step. -/
namespace ThinMatmul.Cascade
noncomputable section

variable {I X m R P e r b H F S Z t g : ℝ}

theorem group_count (hI : 0 ≤ I) (hX : 0 ≤ X) (ht : 0 < t)
    (hp : 0 ≤ b) (hH : 1 ≤ H) (hf : 1 ≤ F) (hs : 0 ≤ S)
    (hz : Z ≤ t*S) (hZ : 0 ≤ Z)
    (batches : b ≤ 3*H) (prod : R ≤ I*(1+H*S))
    (rows : e ≤ I*X*(F*S)) (terms : r ≤ I*X*Z)
    (groups : g*t ≤ (R*X+b*e)*t + b*r) :
    g ≤ I*X*(1+7*(H*F)*S) := by
  have hh := zero_le_one.trans hH
  have f := zero_le_one.trans hf
  have x : R*X ≤ I*(1+H*S)*X := mul_le_mul_of_nonneg_right prod hX
  have y : b*e ≤ 3*H*(I*X*(F*S)) :=
    (mul_le_mul_of_nonneg_left rows hp).trans (mul_le_mul_of_nonneg_right batches (by positivity))
  have z : b*r ≤ 3*H*(I*X*(t*S)) :=
    (mul_le_mul_of_nonneg_left terms hp).trans (mul_le_mul batches
      (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity) (by positivity))
  apply le_of_mul_le_mul_right _ ht
  apply groups.trans
  apply (add_le_add (mul_le_mul_of_nonneg_right (add_le_add x y) ht.le) z).trans
  linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ I*X*H*t*S by positivity)]

theorem group_products {N U T : ℝ} (hN : 0 ≤ N) (ht : 0 < t)
    (hU : 0 ≤ U) (hf : 1 ≤ F) (hs : 0 ≤ S) (one : S ≤ 1)
    (small : 1 ≤ t*S) (pad : m*U ≤ N*(1+S))
    (groups : g ≤ m*(1+7*F*S)) (price : T*t ≤ g*(U*(t+15))) :
    T ≤ N*(1+255*F*S) := by
  have fp := zero_le_one.trans hf
  have a : (1+S)*(1+7*F*S) ≤ 1+15*F*S := by
    linarith only [mul_le_mul_of_nonneg_right hf hs,
      mul_le_mul_of_nonneg_left one (show 0 ≤ F*S by positivity)]
  have b : (1+15*F*S)*(1+15*S) ≤ 1+255*F*S := by
    linarith only [mul_le_mul_of_nonneg_right hf hs,
      mul_le_mul_of_nonneg_left one (show 0 ≤ F*S by positivity)]
  have h : g*U ≤ N*(1+15*F*S) := by
    apply (mul_le_mul_of_nonneg_right groups hU).trans
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right pad (by positivity)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a hN)
  apply le_of_mul_le_mul_right _ ht
  apply price.trans
  rw [← mul_assoc]
  have d : t+15 ≤ (1+15*S)*t := by linarith only [small]
  apply (mul_le_mul h d (by positivity) (by positivity)).trans
  rw [← mul_assoc,mul_assoc N]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b hN) ht.le

theorem group_work {Y u v W V D f N : ℝ}
    (hi : 0 ≤ I) (hx : 0 ≤ X) (hu : 1 ≤ u) (hv : 1 ≤ v) (hn : 0 ≤ N)
    (hH : 1 ≤ H) (hf : 1 ≤ F) (us : Z ≤ u) (vs : Z ≤ v)
    (hp : 0 ≤ b) (batches : b ≤ 3*H) (hw : 0 ≤ W) (work : W ≤ I*H)
    (hY : Y ≤ X) {Y' : ℝ} (hY' : Y' ≤ X)
    (x : f ≤ u*v*(I*X)*F) (y : V ≤ I*X*Z) (z : D ≤ I*X*Z)
    (pad : I*X*(u*v) ≤ N*2) (groups : g ≤ I*X*(1+7*(H*F))) :
    g*(100000000000*u*v) + (u*v*X*W + v*Y*W + u*Y'*W) +
      b*(f + v*V + u*D) ≤ N*(2199023255552*(H*F)) := by
  have up := zero_le_one.trans hu
  have vp := zero_le_one.trans hv
  have hh := zero_le_one.trans hH
  have fp := zero_le_one.trans hf
  have h : H ≤ H*F := le_mul_of_one_le_right hh hf
  have one := hH.trans h
  have base : g ≤ I*X*(8*(H*F)) :=
    groups.trans (mul_le_mul_of_nonneg_left (by linarith only [one]) (by positivity))
  have r : v*Y ≤ u*v*X :=
    (mul_le_mul_of_nonneg_left hY vp).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left vp hu) hx)
  have d : u*Y' ≤ u*v*X :=
    (mul_le_mul_of_nonneg_left hY' up).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right up hv) hx)
  have net : f + v*V + u*D ≤ 3*(u*v*(I*X)*F) := by
    have y' := mul_le_mul_of_nonneg_left (y.trans (mul_le_mul_of_nonneg_left us
      (mul_nonneg hi hx))) vp
    have z' := mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left vs
      (mul_nonneg hi hx))) up
    linarith only [x,y',z',le_mul_of_one_le_right (by positivity : 0 ≤ u*v*(I*X)) hf]
  have outer := mul_le_mul_of_nonneg_left
    (work.trans (mul_le_mul_of_nonneg_left h hi)) (show 0 ≤ u*v*X by positivity)
  have paid := (mul_le_mul_of_nonneg_left net hp).trans
    (mul_le_mul_of_nonneg_right batches (by positivity))
  linarith only [mul_le_mul_of_nonneg_right base (by positivity : 0 ≤ 100000000000*u*v),
    outer,mul_le_mul_of_nonneg_right r hw,mul_le_mul_of_nonneg_right d hw,paid,
    mul_le_mul_of_nonneg_right pad (by positivity : 0 ≤ H*F),show 0 ≤ N*(H*F) by positivity]

end
end ThinMatmul.Cascade
