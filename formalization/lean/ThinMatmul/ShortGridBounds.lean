import ThinMatmul.ShortGridPanels

/-! Finite margins for the square grid. T is a common denominator
for the exceptional row fraction, panel losses, and side rounding.
E bounds vector work and the number of terms per original entry. -/
namespace ThinMatmul.ShortGrid
open GroupingCost
variable {d h x y z r e u v m T E W N B : Nat}

set_option exponentiation.threshold 262144 in
theorem root_large (large : (13*E*T)^262144 ≤ min u v)
    (maximal : min u v < (m+1)^262144) : 13*E*T ≤ m := by
  apply Nat.le_of_not_gt
  intro h
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left h 262144) large) maximal

theorem allowances {F Y Z : Nat}
    (pos : 0 < T) (he : 0 < E) (room : 13*E*T ≤ m)
    (sub : m*m ≤ min u v) (volume : d*(x*y) ≤ 4*((h*x)*(h*y)))
    (zx : z ≤ x) (zy : z ≤ y) (hh : 0 < h)
    (keys : e*T ≤ d*(x*y)) (terms : r ≤ d*(x*y)*E)
    (right : Y ≤ d*(x*y)*E) (decode : Z ≤ d*(x*y)*E)
    (first : F ≤ u*v*(d*(x*y))*W) :
    let b := (h*x)*(h*y)
    T ≤ m ∧ e*T ≤ 4*b ∧ r*T ≤ b*m ∧
      u*v*(x*y*(h*h)) + F + v*(y*z*h + Y) + u*(Z + x*z*d) ≤ b*(u*v)*(2+4*W) := by
  let b := (h*x)*(h*y)
  have big : b*(13*E*T) ≤ b*m := Nat.mul_le_mul_left _ room
  have vector : d*(x*y)*E ≤ 4*b*E := Nat.mul_le_mul_right _ volume
  have rT := Nat.mul_le_mul_right T (Nat.le_trans terms vector)
  have addout : x*z*d ≤ 4*b :=
    Nat.le_trans (by rw [Nat.mul_comm _ d]; exact Nat.mul_le_mul_left d (Nat.mul_le_mul_left x zy)) volume
  have addin : y*z*h ≤ b := by
    have l := Nat.mul_le_mul_left h (Nat.mul_le_mul_left y zx)
    have high := Nat.le_mul_of_pos_left (h*(y*x)) hh
    unfold b
    grind
  have cheap : y*z*h+Y + (Z+x*z*d) ≤ b*m := by
    have h₁ := Nat.le_trans right vector
    have h₂ := Nat.le_trans decode vector
    have h₃ := Nat.le_mul_of_pos_right b he
    have h₄ := Nat.le_mul_of_pos_right (b*(13*E)) pos
    grind
  have joint := vectors sub cheap
  have fg := Nat.le_trans first (Nat.mul_le_mul_right W (Nat.mul_le_mul_left (u*v) volume))
  have hT : T ≤ m := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) he)) room
  refine ⟨hT,Nat.le_trans keys volume,?_,?_⟩
  · grind
  · unfold b at *
    grind

theorem relative {P A : Nat} (pos : 0 < T) (wide : T ≤ m)
    (keys : e*T ≤ 4*B) (terms : r*T ≤ B*m)
    (pad : Close T 3 (B*(u*v)) A)
    (price : P*m*m ≤ ((B+e)*m+r)*(u*v*(m+15))) :
    P*T ≤ A*(T+383) := by
  have h := Nat.lt_of_lt_of_le pos wide
  have sizes : Close T 4 (B+e) B := by unfold Close; grind
  have count' : Close T 5 ((B+e)*m+r) (B*m) := by
    have up := Nat.mul_le_mul_right m sizes
    unfold Close
    grind
  have panel : Close T 15 (u*v*(m+15)) (u*v*m) := by
    exact Close.weaken (show Close m 15 (u*v*(m+15)) (u*v*m) by unfold Close; grind) wide
  have q := (count'.mul panel pos).lower price
  have loss : Close T 95 P (B*(u*v)) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos h h)
    change P*T*(m*m) ≤ B*(u*v)*(T+95)*(m*m)
    change P*m*m*T ≤ B*m*(u*v*m)*(T+95) at q
    grind
  exact loss.trans pad pos

theorem work_bound {A C W' : Nat} (pos : 0 < T) (wide : T ≤ m)
    (keys : e*T ≤ 4*B) (terms : r*T ≤ B*m)
    (pad : Close T 3 (B*(u*v)) A) (cost : C ≤ B*(u*v)*(2+4*W))
    (work : W'*m ≤ C*m + ((B+e)*m+r)*(100000000000*u*v)) :
    W' ≤ A*(2400000000008+16*W) := by
  have hm := Nat.lt_of_lt_of_le pos wide
  have plain : e ≤ e*T := Nat.le_mul_of_pos_right _ pos
  have few : r ≤ r*T := Nat.le_mul_of_pos_right _ pos
  have bat : (B+e)*m+r ≤ 6*(B*m) := by
    have h := Nat.mul_le_mul_right m (Nat.le_trans plain keys)
    grind
  have extra := Nat.mul_le_mul_right (100000000000*u*v) bat
  have fixed := Nat.mul_le_mul_right m cost
  have scaled := Nat.mul_le_mul_right ((600000000002+4*W)*m) (pad.rough pos)
  apply Nat.le_of_mul_le_mul_right _ hm
  grind

end ThinMatmul.ShortGrid
