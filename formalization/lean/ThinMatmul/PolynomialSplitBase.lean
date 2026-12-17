import Std

/-!
Coefficient arrays over abelian groups for the four diagonal blocks of
Lemma B.1. Length bounds mean vanishing beyond a finite prefix. Padding
all arrays by zero lets the very same linear maps act at both lengths.
-/
namespace ThinMatmul.PolynomialSplit
open Lean.Grind AddCommGroup AddCommMonoid
universe v
variable {K : Type v} [AddCommGroup K] {I : Type} {n b r m t : Nat}

scoped instance arrayGroup : AddCommGroup (I → K) where
  zero := fun _ => 0
  add x y := fun i => x i + y i
  neg x := fun i => -x i
  sub x y := fun i => x i - y i
  add_zero x := funext fun i => add_zero (x i)
  add_comm x y := funext fun i => add_comm (x i) (y i)
  add_assoc x y z := funext fun i => add_assoc (x i) (y i) (z i)
  neg_add_cancel x := funext fun i => neg_add_cancel (x i)
  sub_eq_add_neg x y := funext fun i => sub_eq_add_neg (x i) (y i)

@[simp] theorem zero_at (i : I) : (0 : I → K) i = 0 := rfl
@[simp] theorem add_at (f g : I → K) (i : I) : (f+g) i = f i + g i := rfl
@[simp] theorem sub_at (f g : I → K) (i : I) : (f-g) i = f i - g i := rfl
@[simp] theorem neg_at (f : I → K) (i : I) : (-f) i = -f i := rfl

theorem add_pair (x y z w : K) : x+y+(z+w) = x+z+(y+w) := by
  rw [add_assoc, add_left_comm y, ← add_assoc]

theorem sub_pair (x y z w : K) : (x+y)-(z+w) = (x-z)+(y-w) := by
  simp only [sub_eq_add_neg, neg_add, add_pair x y (-z) (-w)]

abbrev Poly (K : Type v) := Nat → K
abbrev Rows (K : Type v) (n : Nat) := Fin n → Poly K

def Short (b : Nat) (x : Poly K) := ∀ j, b ≤ j → x j = 0
def Fits (b : Nat) (x : Rows K n) := ∀ i, Short b (x i)

/-- The slice for the held monomial of degree t. -/
def shift (t : Nat) (x : Poly K) : Poly K :=
  fun i => if t ≤ i then x (i-t) else 0

def shiftRows (t : Nat) (x : Rows K n) : Rows K n := fun i => shift t (x i)
def low (r : Nat) (x : Poly K) : Poly K := fun i => if i < r then x i else 0
def drop (r : Nat) (x : Poly K) : Poly K := fun i => x (r+i)

@[simp] theorem shift_zero (t : Nat) : shift t (0 : Poly K) = 0 := by
  funext i
  simp [shift]

@[simp] theorem low_zero (r : Nat) : low r (0 : Poly K) = 0 := by
  funext i
  simp [low]

@[simp] theorem drop_zero (r : Nat) : drop r (0 : Poly K) = 0 := rfl

theorem shift_add (t : Nat) (x y : Poly K) : shift t (x+y) = shift t x + shift t y := by
  funext i
  simp only [shift, add_at]
  split <;> simp [add_zero]

theorem shift_sub (t : Nat) (x y : Poly K) : shift t (x-y) = shift t x - shift t y := by
  funext i
  simp only [shift, sub_at]
  split <;> simp [sub_self]

theorem low_add (r : Nat) (x y : Poly K) : low r (x+y) = low r x + low r y := by
  funext i
  simp only [low, add_at]
  split <;> simp [add_zero]

theorem shift_shift (r t : Nat) (x : Poly K) : shift r (shift t x) = shift (r+t) x := by
  funext i
  simp only [shift]
  split <;> split <;> simp_all [Nat.sub_sub] <;> grind

theorem shift_comm (r t : Nat) (x : Poly K) :
    shift r (shift t x) = shift t (shift r x) := by
  rw [shift_shift, shift_shift, Nat.add_comm]

theorem low_drop (r : Nat) (x : Poly K) : low r x + shift r (drop r x) = x := by
  funext i
  by_cases h : r ≤ i
  · simp [low, shift, drop, h, Nat.not_lt.mpr h, zero_add]
  · simp [low, shift, h, Nat.lt_of_not_ge h, add_zero]

@[simp] theorem low_shift (r : Nat) (x : Poly K) : low r (shift r x) = 0 := by
  funext i
  simp only [low, shift, zero_at]
  grind

@[simp] theorem drop_low (r : Nat) (x : Poly K) : drop r (low r x) = 0 := by
  funext i
  simp [low, drop, Nat.not_lt.mpr (Nat.le_add_right r i)]

@[simp] theorem drop_shift (r : Nat) (x : Poly K) : drop r (shift r x) = x := by
  funext i
  simp [drop, shift]

theorem drop_add (r : Nat) (x y : Poly K) : drop r (x+y) = drop r x + drop r y := rfl
theorem drop_sub (r : Nat) (x y : Poly K) : drop r (x-y) = drop r x - drop r y := rfl

theorem short_zero (b : Nat) : Short b (0 : Poly K) := fun _ _ => rfl

theorem Short.mono {x : Poly K} (hx : Short b x) (h : b ≤ m) : Short m x :=
  fun i hi => hx i (Nat.le_trans h hi)

theorem Short.add {x y : Poly K} (hx : Short b x) (hy : Short b y) : Short b (x+y) := by
  intro i hi
  simp [hx i hi, hy i hi, add_zero]

theorem Short.sub {x y : Poly K} (hx : Short b x) (hy : Short b y) : Short b (x-y) := by
  intro i hi
  simp [hx i hi, hy i hi, sub_self]

theorem Short.neg {x : Poly K} (hx : Short b x) : Short b (-x) := by
  intro i hi
  simp [hx i hi, neg_zero]

theorem Short.shifted {x : Poly K} (hx : Short b x) (ht : t ≤ m) :
    Short (b+m) (shift t x) := by
  intro i hi
  simp [shift, hx (i-t) (by omega)]

theorem Short.dropped {x : Poly K} (hx : Short (b+r) x) : Short b (drop r x) :=
  fun i hi => hx (r+i) (by omega)

theorem short_low (r : Nat) (x : Poly K) : Short r (low r x) := by
  intro i hi
  simp [low, Nat.not_lt.mpr hi]

def cons (x : Poly K) (y : Rows K n) : Rows K (n+1) := Fin.cases x y
def tail (x : Rows K (n+1)) : Rows K n := fun i => x i.succ
def first (n : Nat) (x : Poly K) : Rows K (n+1) := cons x 0

omit [AddCommGroup K] in
@[simp] theorem cons_zero (x : Poly K) (y : Rows K n) : cons x y 0 = x := rfl
omit [AddCommGroup K] in
@[simp] theorem cons_succ (x : Poly K) (y : Rows K n) (i : Fin n) :
    cons x y i.succ = y i := by simp [cons]
omit [AddCommGroup K] in
@[simp] theorem tail_cons (x : Poly K) (y : Rows K n) : tail (cons x y) = y := by
  funext i
  simp [tail]

omit [AddCommGroup K] in
@[simp] theorem cons_eta (x : Rows K (n+1)) : cons (x 0) (tail x) = x := by
  funext i
  cases i using Fin.cases <;> simp [tail]

theorem cons_add (x y : Poly K) (a b : Rows K n) :
    cons (x+y) (a+b) = cons x a + cons y b := by
  funext i
  cases i using Fin.cases <;> simp

theorem first_add (n : Nat) (x y : Poly K) :
    first n (x+y) = first n x + first n y := by
  simp [first, ← cons_add, add_zero]

theorem fits_zero (n b : Nat) : Fits b (0 : Rows K n) := fun _ => short_zero b

theorem Fits.tail {x : Rows K (n+1)} (hx : Fits b x) : Fits b (PolynomialSplit.tail x) :=
  fun i => hx i.succ

theorem Fits.add {x y : Rows K n} (hx : Fits b x) (hy : Fits b y) : Fits b (x+y) :=
  fun i => (hx i).add (hy i)

theorem Fits.sub {x y : Rows K n} (hx : Fits b x) (hy : Fits b y) : Fits b (x-y) :=
  fun i => (hx i).sub (hy i)

theorem Fits.shifted {x : Rows K n} (hx : Fits b x) (ht : t ≤ m) :
    Fits (b+m) (shiftRows t x) := fun i => (hx i).shifted ht

theorem fits_cons {x : Poly K} {y : Rows K n} (hx : Short b x) (hy : Fits b y) :
    Fits b (cons x y) := by
  intro i
  cases i using Fin.cases
  · exact hx
  · simpa using hy _

theorem fits_first (n : Nat) {x : Poly K} (hx : Short b x) :
    Fits b (first n x) := fits_cons hx (fits_zero _ _)

theorem shiftRows_add (t : Nat) (x y : Rows K n) :
    shiftRows t (x+y) = shiftRows t x + shiftRows t y :=
  funext fun i => shift_add t (x i) (y i)

theorem shiftRows_cons (t : Nat) (x : Poly K) (y : Rows K n) :
    shiftRows t (cons x y) = cons (shift t x) (shiftRows t y) := by
  funext i
  cases i using Fin.cases <;> simp [shiftRows]

theorem shiftRows_first (t n : Nat) (x : Poly K) :
    shiftRows t (first n x) = first n (shift t x) := by
  have : shiftRows t (0 : Rows K n) = 0 := funext fun _ => shift_zero t
  simp [first, shiftRows_cons, this]

end ThinMatmul.PolynomialSplit
