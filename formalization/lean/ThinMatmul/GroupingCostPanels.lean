import ThinMatmul.GroupingCost

/-!
# Filling both sides by rectangular panels

The length of a short list controls work on the first input.
The number of terms and the scalar vector work can be larger.
Panel counts include the last partial panel of each form.
-/
namespace ThinMatmul.GroupingCost
open ThreeSteps (Size Fits)
variable {T E B A g R m p W u v : Nat}

theorem count (pos : 0 < m) (terms : R*T ≤ B*m) (list : Close T E g B)
    (groups : p*m ≤ g*m + R) : Close T (E+1) p B := by
  have l := Nat.mul_le_mul_right m list
  have h := Nat.mul_le_mul_right T groups
  apply Nat.le_of_mul_le_mul_right _ pos
  grind

theorem panel_products {P : Nat} (pos : 0 < T) (wide : T ≤ m)
    (panels : Close T E p B) (products : P*m ≤ u*v*(m+15)) :
    Close T (join E 15) (p*P) (B*(u*v)) :=
  panels.mul (Close.weaken products wide) pos

theorem vectors {r z : Nat} (small : m*m ≤ min u v) (cost : r+z ≤ B*m) :
    v*r + u*z ≤ B*(u*v) := by
  have h : m ≤ m*m := by
    by_cases p : 0 < m
    · exact Nat.le_mul_of_pos_right _ p
    · omega
  have left := Nat.le_trans h (Nat.le_trans small (Nat.min_le_left ..))
  have right := Nat.le_trans h (Nat.le_trans small (Nat.min_le_right ..))
  rcases Nat.le_total u v with g|g
  · have a := Nat.mul_le_mul_right z g
    have b := Nat.mul_le_mul_left v (Nat.le_trans cost (Nat.mul_le_mul_left B left))
    grind
  · have a := Nat.mul_le_mul_right r g
    have b := Nat.mul_le_mul_left u (Nat.le_trans cost (Nat.mul_le_mul_left B right))
    grind

theorem work {L F r z U C : Nat} (pos : 0 < T) (panels : Close T E p B)
    (small : m*m ≤ min u v) (first : F ≤ B*(u*v)*L)
    (other : r+z ≤ B*m) (panel : U ≤ C*u*v)
    (cost : W ≤ F + v*r + p*U + u*z) :
    W ≤ B*(u*v)*(L+1+(1+E)*C) := by
  have vec := vectors small other
  have bat := Nat.mul_le_mul (panels.rough pos) panel
  grind

/-- With T = 2^saving, both estimates have the same right-hand area.
The integer A can be the exact target area or a common reference
area for the rounded target sides. -/
theorem transfer {s : Size} {saving out F r z C U P : Nat}
    (list : Close (2^saving) E g B)
    (terms : R*2^saving ≤ B*m) (groups : p*m ≤ g*m + R)
    (wide : 2^saving ≤ m) (small : m*m ≤ min u v)
    (first : F ≤ B*(u*v)*A) (other : r+z ≤ B*m)
    (panel : U ≤ C*u*v) (prod : P*m ≤ u*v*(m+15))
    (cost : W ≤ F + v*r + p*U + u*z)
    (pad : Close (2^saving) 15 (B*(u*v)) s.area)
    (allowW : 16*(A+1+(1+(E+1))*C) ≤ 2^out)
    (allowP : join (join (E+1) 15) 15 ≤ 2^out) :
    Fits s out saving W (p*P) := by
  have pos := Nat.pow_pos (by decide : 0 < 2) (n:=saving)
  have q := count (Nat.lt_of_lt_of_le pos wide) terms list groups
  have a := work pos q small first other panel cost
  have b := (panel_products pos wide q prod).trans pad pos
  constructor
  · refine Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_right _ (pad.rough pos)) ?_)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ allowW
  · exact Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.add_le_add_left allowP _))

end ThinMatmul.GroupingCost
