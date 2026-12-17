import ThinMatmul.FiniteCuts

/-!
# Summing the stored slots of the four-label construction

The estimates include the number of tests, the ratio of available
slots to the target dimension m, and the cost in scalar forms of
projecting one stored slot through the extension basis.
-/

namespace ThinMatmul.FiniteCuts
open Lean.Grind Std ThinMatmul.GradedMoments ThinMatmul.WeightedScan
attribute [local instance] Semiring.natCast

universe v
variable {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [OrderedRing A] [DecidableLE A]
variable {n B k r m h : Nat} {a : A}

structure Slice (A : Type v) [CommRing A] [LE A] where
  slot : Type
  rows : List slot
  grade : slot → A
  digits : List (Digit A)
  law : (rows.map grade).Perm (outcomes digits)

def selected (n : Nat) (s : Slice A) :=
  s.rows.countP (extreme s.grade ((n:A)^6))

def extras (n degree : Nat) (tests : List (Slice A)) :=
  degree * (tests.map (selected n)).sum

theorem aggregate (E : Exponential A) (localExp : LocalBounds E)
    (hn : 0 < n) (hB : 0 < B) (norm : a*((2*B*n^2:Nat):A) = 1)
    (tests : List (Slice A)) (size : ∀ s ∈ tests, s.digits.length ≤ B*n^8)
    (slots : ∀ s ∈ tests, s.rows.length ≤ m) :
    (tests.map (selected n)).sum * 2^(saving n B) ≤ tests.length * (2*m) := by
  induction tests with
  | nil => simp
  | cons s l ih =>
    have first := array_tail E localExp hn hB norm s.grade s.rows s.digits
      (size s List.mem_cons_self) s.law
    have next := ih (fun f hf => size f (List.mem_cons_of_mem s hf))
      (fun f hf => slots f (List.mem_cons_of_mem s hf))
    rw [List.map_cons, List.sum_cons, Nat.add_mul, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add next (Nat.le_trans first (Nat.mul_le_mul_left _ (slots s List.mem_cons_self)))

theorem saving_large (hB : 0 < B) (hr : r ≤ n) (large : 4*B*(3*k+2) ≤ n) :
    1 + 3*(k*n^2*r) + n^3 ≤ saving n B := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) large
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*B)).mpr
  have factor : k*n^2*r ≤ k*n^3 := by
    rw [Nat.pow_succ _ 2, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hr
  have unit : 1 ≤ n^3 := Nat.pow_pos hn
  calc
    _ ≤ ((3*k+2)*n^3)*(4*B) := Nat.mul_le_mul_right _ (by grind)
    _ = (4*B*(3*k+2))*n^3 := by grind
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ large
    _ = n^4 := by grind

theorem storage_arithmetic {count degree tests w : Nat}
    (cap : count * 2^w ≤ tests * (2*(m*2^h)))
    (ht : tests ≤ 2^h) (hd : degree ≤ 2^h) (hw : 1 + 3*h + n^3 ≤ w) :
    degree * count * 2^(n^3) ≤ m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := w))
  calc
    _ = degree * 2^(n^3) * (count * 2^w) := by grind
    _ ≤ (2^h * 2^(n^3)) * (2^h * (2*(m*2^h))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hd) (Nat.le_trans cap (Nat.mul_le_mul_right _ ht))
    _ = m * 2^(1 + 3*h + n^3) := by
      rw [show 1 + 3*h + n^3 = 1 + h + h + h + n^3 by omega]
      simp only [Nat.pow_add, Nat.pow_one]
      grind
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hw)

/-- Concrete stored-form saving including descent. Here k absorbs
the constants in the log slot inflation, log test count and log
extension degree, all measured in units n²r. -/
theorem stored_forms (E : Exponential A) (localExp : LocalBounds E)
    (hn : 0 < n) (hB : 0 < B) (norm : a*((2*B*n^2:Nat):A) = 1)
    (tests : List (Slice A)) (degree : Nat)
    (size : ∀ s ∈ tests, s.digits.length ≤ B*n^8)
    (slots : ∀ s ∈ tests, s.rows.length ≤ m*2^(k*n^2*r))
    (many : tests.length ≤ 2^(k*n^2*r)) (ext : degree ≤ 2^(k*n^2*r))
    (hr : r ≤ n) (large : 4*B*(3*k+2) ≤ n) :
    extras n degree tests * 2^(n^3) ≤ m :=
  storage_arithmetic (aggregate E localExp hn hB norm tests size slots)
    many ext (saving_large hB hr large)

/-- A fixed target saving, retaining the factor n needed before
descent. -/
theorem arbitrary_saving {f u : Nat} (hu : u ≤ n) (hn : 2 ≤ n)
    (small : f * 2^(n^3) ≤ m) : n*f*2^u ≤ m := by
  have l : 2*n ≤ n^3 := by
    have up : 2 ≤ n^2 := Nat.le_trans hn (by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ up
  calc
    _ ≤ 2^n * f * 2^u := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self))
    _ = f * 2^(n+u) := by rw [Nat.pow_add]; grind
    _ ≤ f * 2^(n^3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := small

end ThinMatmul.FiniteCuts
