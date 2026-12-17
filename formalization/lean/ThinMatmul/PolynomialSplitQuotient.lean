import ThinMatmul.PolynomialSplitBase

/-!
The three quotient blocks of Lemma B.1. The two outer intervals have
equal length. Store the middle interval last, in reversed order.
-/
namespace ThinMatmul.PolynomialSplit
open Lean.Grind AddCommGroup AddCommMonoid
universe v
variable {K : Type v} [AddCommGroup K] {b c m t : Nat}

/-- Assemble the outer blocks x,y and the reversed middle block z. -/
def pack (b c : Nat) (x y z : Poly K) : Poly K := fun i =>
  if i < b then x i else if i < b+c then z (b+c-1-i) else y (i-(b+c))

def left (b : Nat) (q : Poly K) : Poly K := low b q
def right (b c : Nat) (q : Poly K) : Poly K := drop (b+c) q
def middle (b c : Nat) (q : Poly K) : Poly K :=
  fun i => if i < c then q (b+c-1-i) else 0

/-- The transpose slice reads input i+t at output i, for i<c. -/
def transpose (c t : Nat) (z : Poly K) : Poly K := low c (drop t z)

theorem pack_add (b c : Nat) (x y z u v w : Poly K) :
    pack b c (x+u) (y+v) (z+w) = pack b c x y z + pack b c u v w := by
  funext i
  simp only [pack, add_at]
  split
  · rfl
  · split <;> rfl

theorem middle_add (b c : Nat) (q s : Poly K) :
    middle b c (q+s) = middle b c q + middle b c s := by
  funext i
  simp only [middle, add_at]
  split <;> simp [add_zero]

theorem short_pack (c : Nat) (x z : Poly K) {y : Poly K} (hy : Short b y) :
    Short (2*b+c) (pack b c x y z) := by
  intro i hi
  simp only [pack, ite_eq_right (show ¬ i < b by omega), ite_eq_right (show ¬ i < b+c by omega)]
  exact hy _ (by omega)

theorem short_right {q : Poly K} (hq : Short (2*b+c) q) : Short b (right b c q) :=
  fun i hi => hq (b+c+i) (by omega)

theorem short_middle (b c : Nat) (q : Poly K) : Short c (middle b c q) := by
  intro i hi
  simp [middle, Nat.not_lt.mpr hi]

theorem pack_left {x : Poly K} (hx : Short b x) (c : Nat) (y z : Poly K) :
    left b (pack b c x y z) = x := by
  funext i
  by_cases h : i < b
  · simp [left, low, pack, h]
  · simp [left, low, h, hx i (Nat.le_of_not_lt h)]

omit [AddCommGroup K] in
theorem pack_right (b c : Nat) (x y z : Poly K) : right b c (pack b c x y z) = y := by
  funext i
  simp only [right, drop, pack, ite_eq_right (show ¬ b+c+i < b by omega),
    ite_eq_right (show ¬ b+c+i < b+c by omega), Nat.add_sub_cancel_left]

theorem pack_middle {z : Poly K} (hz : Short c z) (b : Nat) (x y : Poly K) :
    middle b c (pack b c x y z) = z := by
  funext i
  by_cases h : i < c
  · simp only [middle, ite_eq_left h, pack, ite_eq_right (show ¬ b+c-1-i < b by omega),
      ite_eq_left (show b+c-1-i < b+c by omega)]
    congr 1
    omega
  · simp [middle, h, hz i (Nat.le_of_not_lt h)]

theorem unpack (b c : Nat) (q : Poly K) :
    pack b c (left b q) (right b c q) (middle b c q) = q := by
  funext i
  simp only [pack]
  split
  · simp_all [left, low]
  split
  · simp only [middle, ite_eq_left (show b+c-1-i < c by omega)]
    congr 1
    omega
  · simp only [right, drop]
    congr 1
    omega

/-- No input from the right reaches the left outputs. -/
theorem left_shift {x : Poly K} (hx : Short b x) (y z : Poly K) (c : Nat) (ht : t ≤ m) :
    left (b+m) (shift t (pack b (c+m) x y z)) =
      shift t x + left (b+m) (shift t (pack b (c+m) 0 0 z)) := by
  funext i
  simp only [left, low, shift, pack, add_at, zero_at]
  by_cases hi : i < b+m
  · rw [ite_eq_left hi, ite_eq_left hi]
    split
    · rw [ite_eq_left (show i-t < b+(c+m) by omega), ite_eq_left (show i-t < b+(c+m) by omega)]
      split
      · exact (add_zero _).symm
      · rw [hx _ (by omega), zero_add]
    · exact (add_zero _).symm
  · rw [ite_eq_right hi, ite_eq_right hi, add_zero]
    split
    · exact (hx _ (by omega)).symm
    · rfl

/-- Only the middle interval can spill into the right outputs. -/
theorem right_shift (ht : t ≤ m) (b c : Nat) (x y z : Poly K) :
    right (b+m) c (shift t (pack b (c+m) x y z)) =
      shift t y + right (b+m) c (shift t (pack b (c+m) 0 0 z)) := by
  funext i
  simp only [right, drop, shift, pack, add_at, zero_at,
    ite_eq_left (show t ≤ b+m+c+i by omega), ite_eq_right (show ¬ b+m+c+i-t < b by omega)]
  by_cases hi : t ≤ i
  · simp only [ite_eq_right (show ¬ b+m+c+i-t < b+(c+m) by omega), ite_eq_left hi, add_zero]
    congr 1
    omega
  · simp [show b+m+c+i-t < b+(c+m) by omega, hi, zero_add]

/-- Reversing both middle intervals gives the transposed slice. -/
theorem middle_shift (ht : t ≤ m) (b c : Nat) (x y z : Poly K) :
    middle (b+m) c (shift t (pack b (c+m) x y z)) = transpose c t z := by
  funext i
  simp only [middle, transpose, low, drop, shift, pack]
  split
  · rw [ite_eq_left (show t ≤ b+m+c-1-i by omega),
      ite_eq_right (show ¬ b+m+c-1-i-t < b by omega),
      ite_eq_left (show b+m+c-1-i-t < b+(c+m) by omega)]
    congr 1
    omega
  · rfl

end ThinMatmul.PolynomialSplit
