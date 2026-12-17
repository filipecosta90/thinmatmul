import RamWrite
/-! Preprocessing cost. The full 2^(2h) pair tables, including all
unused masks, are built by actual bounded programs. Their arithmetic
and all indexing overhead are absorbed by a smaller power of two
than the total scalar-output budget. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}

open Straight
variable {I J O : Type} {a b c W : ℕ} {l : List (Digit A)} {p : Chip C}
open scoped Classical
noncomputable section

open PackedRam (rowOrder adjacent left matrix)


private def Stretch (h r x y : ℕ) := x ≤ y*2^(r*h)

private theorem cube (h : ℕ) : Stretch h 1 h 1 := by
  simpa [Stretch] using Nat.lt_two_pow_self (n:=h) |>.le

namespace Stretch
variable {i j x y z w : ℕ}

private theorem num (h r x : ℕ) : Stretch h r x x :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private theorem power (h i : ℕ) : Stretch h i (2^(i*h)) 1 := by simp [Stretch]

private theorem times (a : Stretch h i x y) (b : Stretch h j z w) :
    Stretch h (i+j) (x*z) (y*w) := by
  unfold Stretch at *
  rw [add_mul,pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul a b

private theorem plus (a : Stretch h i x y) (b : Stretch h i z w) :
    Stretch h i (x+z) (y+w) := by
  unfold Stretch at *
  rw [add_mul]
  exact Nat.add_le_add a b

private theorem inc (a : Stretch h i x y) (ij : i ≤ j) : Stretch h j x y :=
  Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ij)))

end Stretch

def early (C : ℕ) :=
  3*(C*(unaryCost 1+16)) + C*(C*(buildCost 1 C+16))

theorem setup_bound (h C : ℕ) : setupCost h C ≤ early C * 2^(5*h) := by
  have unary : Stretch h 1 (unaryCost h) (unaryCost 1) :=
    (Stretch.num h 1 1).plus ((cube h).times (Stretch.num h 0 10))
  have basis : Stretch h 1 (basisCost h C) (basisCost 1 C) :=
    (Stretch.num h 1 _).plus (((Stretch.num h 0 2).times
      ((Stretch.num h 0 C).times (cube h))).times (Stretch.num h 0 _))
  have build : Stretch h 3 (buildCost h C) (buildCost 1 C) :=
    (Stretch.num h 3 1).plus ((cube h).times (((((Stretch.num h 2 1).plus
      ((cube h).times (((basis.plus (Stretch.num h 1 8)).plus (Stretch.num h 1 _)).plus
        (Stretch.num h 1 2)))).plus (Stretch.num h 2 8)).plus (Stretch.num h 2 _)).plus
          (Stretch.num h 2 2)))
  have up := Stretch.power h 1
  rw [one_mul] at up
  have first := ((Stretch.num h 0 3).times ((Stretch.num h 0 C).times
    (up.times (unary.plus (Stretch.num h 1 16))))).inc (by decide : 0+(0+(1+1)) ≤ 5)
  have second := (Stretch.num h 0 C).times ((Stretch.num h 0 C).times
    ((Stretch.power h 2).times (build.plus (Stretch.num h 3 16))))
  rw [one_mul] at first second
  exact first.plus second

theorem room_of_capacity (hh : 0 < h) (hc : 0 < C) (big : 2^((2*C+8)*h) ≤ W) :
    Room h C W := by
  have z := Nat.le_mul_of_pos_right C hh
  rw [add_mul,mul_assoc] at big
  refine ⟨hh,hc,?_,?_,?_⟩
  · exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 4 < 2*(C*h)+8*h)).trans_le big
  · change 2^2*2^(C*h) < _
    rw [← pow_add]
    exact (Nat.pow_lt_pow_right (by decide) (by omega)).trans_le big
  · have hi : C ≤ 2^(C*h) := z.trans (Nat.lt_two_pow_self (n:=C*h)).le
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^h)
      (Nat.mul_le_mul_right (2^h) (Nat.mul_le_mul hi hi)))
    rw [← pow_add,← pow_add,← pow_add]
    exact (Nat.pow_lt_pow_right (by decide) (by omega)).trans_le big

theorem small_groups (hh : 0 < h) (s : ℕ) : lanes h s ≤ h := by
  exact max_le hh (Nat.div_le_self ..)

theorem minimum_area (hh : 0 < h) (s : ℕ) (budget : 2^(16*h) ≤ a*c) :
    2^(5*h) ≤ a*blocks c (lanes h s) := by
  have lo := (blocks_bounds c (PackedRam.lanes_pos h s)).1
  have hi := (small_groups hh s).trans (Nat.lt_two_pow_self (n:=h)).le
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos h)
  rw [← pow_add,mul_assoc a]
  exact (Nat.pow_le_pow_right (by decide) (by omega : 5*h+h ≤ 16*h)).trans
    (budget.trans (Nat.mul_le_mul_left _ (lo.trans (Nat.mul_le_mul_left _ hi))))

end
end ThinMatmul.WordRAM
