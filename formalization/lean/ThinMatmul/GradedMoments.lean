import ThinMatmul.WeightedScanScores

/-!
# Centered bits and exponential tails, the companion and Appendix H

A finite product distribution is defined recursively by its independent
Bernoulli biases. Its mean, variance and moment bound are derived from
that recursion. The only analytic inputs to the moment estimate, beyond
the exponential laws used for the scan, are the local scalar bounds
1+x ≤ e(x) ≤ 1+x+x² for |x| ≤ 1.
-/

namespace ThinMatmul.GradedMoments
open Lean.Grind Std ThinMatmul.WeightedScan
attribute [local instance] Semiring.natCast

universe v
variable {A : Type v} [CommRing A] [LE A]

structure Bit (A : Type v) [CommRing A] [LE A] where
  p : A
  lo : 0 ≤ p
  hi : p ≤ 1

structure LocalBounds (E : Exponential A) : Prop where
  lower : ∀ x, 0 ≤ x → x ≤ 1 → 1+x ≤ E.e x
  upper : ∀ x, -1 ≤ x → x ≤ 1 → E.e x ≤ 1+x+x^2

def Bit.var (b : Bit A) := b.p * (1-b.p)

def variance (bits : List (Bit A)) := (bits.map Bit.var).sum

/-- Expectation under the sum of independent centered bits. -/
def expect : List (Bit A) → (A → A) → A
  | [], f => f 0
  | b :: bs, f =>
    (1-b.p) * expect bs (fun x => f (x + (-b.p))) +
    b.p * expect bs (fun x => f (x + (1-b.p)))

theorem expect_const (bs : List (Bit A)) (c : A) : expect bs (fun _ => c) = c := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [expect, ih]; grind

theorem expect_mul (bs : List (Bit A)) (c : A) (f : A → A) :
    expect bs (fun x => f x * c) = expect bs f * c := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih => rw [expect, expect, ih, ih]; grind

theorem centered (bs : List (Bit A)) : expect bs (fun x => x) = 0 := by
  suffices aux : ∀ c, expect bs (fun x => x + c) = c by
    simpa only [Semiring.add_zero] using aux 0
  induction bs with
  | nil => intro c; rw [expect, AddCommMonoid.zero_add]
  | cons b bs ih =>
    intro c
    rw [expect]
    simp only [Semiring.add_assoc, ih]
    grind

theorem second_moment (bs : List (Bit A)) :
    expect bs (fun x => x^2) = variance bs := by
  suffices aux : ∀ c, expect bs (fun x => (x+c)^2) = variance bs + c^2 by
    have h := aux 0
    simp only [Semiring.add_zero] at h
    exact h.trans (by grind)
  induction bs with
  | nil =>
    intro c
    simp [expect, variance, AddCommMonoid.zero_add]
  | cons b bs ih =>
    intro c
    rw [expect]
    simp only [Semiring.add_assoc, ih, variance, List.map_cons, List.sum_cons, Bit.var]
    grind

variable [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

theorem Bit.var_range (b : Bit A) : 0 ≤ b.var ∧ b.var ≤ 1 := by
  have lo := b.lo
  have hi := b.hi
  have comp : 0 ≤ 1-b.p := by grind
  have h := OrderedRing.mul_le_mul_of_nonneg_right hi comp
  exact ⟨OrderedRing.mul_nonneg lo comp, by unfold Bit.var; grind⟩

theorem variance_range (bs : List (Bit A)) : 0 ≤ variance bs ∧ variance bs ≤ (bs.length:A) := by
  induction bs with
  | nil => simp [variance, Semiring.natCast_zero, Std.le_refl]
  | cons b bs ih =>
    have h := b.var_range
    simp only [variance, List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_succ] at ih ⊢
    grind

private theorem product_range {a b : A} (lo : -1 ≤ a) (hi : a ≤ 1)
    (l : 0 ≤ b) (r : b ≤ 1) : -1 ≤ a*b ∧ a*b ≤ 1 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right lo l
  have := OrderedRing.mul_le_mul_of_nonneg_right hi l
  grind

private theorem sq_range {a : A} (lo : -1 ≤ a) (hi : a ≤ 1) :
    0 ≤ a^2 ∧ a^2 ≤ 1 := by
  by_cases h : 0 ≤ a
  · have v := OrderedRing.mul_nonneg h h
    have b := product_range lo hi h hi
    grind
  · have h' : 0 ≤ -a := by grind
    have v := OrderedRing.mul_nonneg h' h'
    have b := product_range lo hi h' (by grind)
    grind

variable (E : Exponential A) (localExp : LocalBounds E)
include localExp

/-- Equation (bit) for either sign of a normalized centered bit.
Taking a = ±1/w yields exactly the variance divided by w². -/
theorem bit_moment (b : Bit A) {a : A} (lo : -1 ≤ a) (hi : a ≤ 1) :
    (1-b.p) * E.e (a*(-b.p)) + b.p * E.e (a*(1-b.p)) ≤ E.e (a^2 * b.var) := by
  have low := b.lo
  have high := b.hi
  have comp : 0 ≤ 1-b.p := by grind
  have left := product_range lo hi low high
  have right := product_range lo hi comp (by grind)
  have neg := localExp.upper (a * (-b.p)) (by grind) (by grind)
  have pos := localExp.upper (a * (1-b.p)) right.1 right.2
  have upper := OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left neg comp)
    (OrderedRing.mul_le_mul_of_nonneg_left pos low)
  have v := b.var_range
  have sq := sq_range lo hi
  have small := OrderedRing.mul_le_mul_of_nonneg_left v.2 sq.1
  have lower := localExp.lower (a^2 * b.var) (OrderedRing.mul_nonneg sq.1 v.1) (by grind)
  refine Std.le_trans upper (Std.le_trans ?_ lower)
  unfold Bit.var
  grind

omit localExp in
theorem nonneg_moment (bs : List (Bit A)) (a : A) :
    0 ≤ expect bs (fun x => E.e (a*x)) := by
  suffices aux : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ expect bs f from aux _ (fun _ => E.nonneg _)
  induction bs with
  | nil => intro f h; exact h _
  | cons b bs ih =>
    intro f h
    have hi := b.hi
    rw [expect]
    have l := OrderedRing.mul_nonneg (show 0 ≤ 1-b.p by grind)
      (ih (fun x => f (x + (-b.p))) (fun _ => h _))
    have r := OrderedRing.mul_nonneg b.lo
      (ih (fun x => f (x + (1-b.p))) (fun _ => h _))
    grind

/-- Multiply the moment estimates over all bits, without imposing
identical biases or a fixed number of coordinates. -/
theorem moment (bs : List (Bit A)) {a : A} (lo : -1 ≤ a) (hi : a ≤ 1) :
    expect bs (fun x => E.e (a*x)) ≤ E.e (a^2 * variance bs) := by
  induction bs with
  | nil =>
    simp [expect, variance, Semiring.mul_zero, Std.le_refl]
  | cons b bs ih =>
    have left := OrderedRing.mul_le_mul_of_nonneg_left (bit_moment E localExp b lo hi)
      (nonneg_moment E bs a)
    have right := OrderedRing.mul_le_mul_of_nonneg_right ih (E.nonneg (a^2 * b.var))
    have expand (c : A) :
        expect bs (fun x => E.e (a*(x+c))) =
          expect bs (fun x => E.e (a*x)) * E.e (a*c) := by
      simp only [Semiring.left_distrib, E.add]
      exact expect_mul bs _ _
    rw [expect, expand, expand, show variance (b::bs) = b.var + variance bs from rfl,
      Semiring.left_distrib, E.add]
    have := Std.le_trans left right
    grind

end ThinMatmul.GradedMoments
