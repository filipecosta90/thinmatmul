import ThinMatmul.GradedMomentsCutoff

/-!
# Numerical cutoff in the four-label construction

At most B n⁸ independent grade bits and a reciprocal scale
a = 1/(2B n²) suffice. With threshold n⁶ the retained fraction is
bounded by 2 / 2^floor(n⁴/(4B)). No limit estimate enters the bound.
-/

namespace ThinMatmul.FiniteCuts
open Lean.Grind Std ThinMatmul.GradedMoments ThinMatmul.WeightedScan
attribute [local instance] Semiring.natCast

universe v
variable {I : Type} {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A]
variable {n B : Nat} {a : A}

def saving (n B : Nat) := n^4 / (4*B)

variable [OrderedRing A]

private theorem scale_range (hn : 0 < n) (hB : 0 < B) (norm : a*((2*B*n^2:Nat):A) = 1) :
    0 < a ∧ a ≤ 1 := by
  have pos : 0 < 2*B*n^2 := Nat.mul_pos (by omega) (Nat.pow_pos hn)
  have ge := OrderedRing.natCast_le_natCast_of_le (R := A) _ _ pos
  have hp := OrderedRing.pos_natCast_of_pos (R := A) _ pos
  rw [Semiring.natCast_one] at ge
  have positive : 0 < a := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right (show a ≤ 0 by grind) (Std.le_of_lt hp)
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_left ge (Std.le_of_lt positive)
  exact ⟨positive, by grind⟩

theorem exponent_bound (hn : 0 < n) (hB : 0 < B) (norm : a*((2*B*n^2:Nat):A) = 1)
    {bits : Nat} (size : bits ≤ B*n^8) :
    a^2 * (bits:A) - a*(n:A)^6 ≤ -(saving n B:A) := by
  have pos := (scale_range hn hB norm).1
  have up := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.natCast_le_natCast_of_le (R := A) _ _ size)
    (OrderedRing.mul_nonneg (Std.le_of_lt pos) (Std.le_of_lt pos))
  rw [Semiring.natCast_mul, Semiring.natCast_pow] at up
  have fit : saving n B * (4*B) ≤ n^4 := Nat.div_mul_le_self _ _
  have fit' := OrderedRing.natCast_le_natCast_of_le (R := A) _ _ fit
  rw [Semiring.natCast_mul, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 4,
    Semiring.natCast_pow] at fit'
  rw [Semiring.natCast_mul, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2,
    Semiring.natCast_pow] at norm
  have balance : 2*(a*a*((B:A)*(n:A)^8)) = a*(n:A)^6 := by
    calc
      _ = (a*(2*(B:A)*(n:A)^2))*(a*(n:A)^6) := by grind
      _ = _ := by rw [norm, Semiring.one_mul]
  have final : 4*(B:A) * (a*(n:A)^6) = 2*(n:A)^4 := by
    calc
      _ = (a*(2*(B:A)*(n:A)^2))*(2*(n:A)^4) := by grind
      _ = _ := by rw [norm, Semiring.one_mul]
  have hn' := OrderedRing.pos_natCast_of_pos (R := A) B hB
  have twice : 2*(saving n B:A) ≤ a*(n:A)^6 := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_lt_mul_of_pos_left
      (show a*(n:A)^6 < 2*(saving n B:A) by grind) hn'
    grind
  grind

variable (E : Exponential A) (localExp : LocalBounds E)
include localExp

theorem exponential_nat (h : Nat) : ((2^h:Nat):A) ≤ E.e (h:A) := by
  have first : (2:A) ≤ E.e 1 := by
    have := localExp.lower 1 (Std.le_of_lt OrderedRing.zero_lt_one) (Std.le_refl _)
    grind
  induction h with
  | zero => rw [Nat.pow_zero, Semiring.natCast_one, Semiring.natCast_zero, E.zero]; exact Std.le_refl _
  | succ h ih =>
    rw [Nat.pow_succ, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2,
      Semiring.natCast_succ, E.add]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left first OrderedRing.natCast_nonneg)
      (OrderedRing.mul_le_mul_of_nonneg_right ih (E.nonneg 1))

theorem binary_bound {count slots h : Nat} {r : A} (hr : r ≤ -(h:A))
    (bound : (count:A) ≤ 2*(slots:A)*E.e r) :
    count*2^h ≤ 2*slots := by
  have first := OrderedRing.mul_le_mul_of_nonneg_left (exponential_nat E localExp h)
    (OrderedRing.natCast_nonneg (R := A) (a := count))
  have second := OrderedRing.mul_le_mul_of_nonneg_right bound (E.nonneg (h:A))
  have last := E.mono (show r + (h:A) ≤ 0 by grind)
  rw [E.add, E.zero] at last
  have up := OrderedRing.mul_le_mul_of_nonneg_left last
    (OrderedRing.mul_nonneg (by grind : (0:A) ≤ 2)
      (OrderedRing.natCast_nonneg (R := A) (a := slots)))
  rw [Semiring.mul_one] at up
  rw [Semiring.mul_assoc] at second
  apply OrderedRing.le_of_natCast_le_natCast (R := A)
  rw [Semiring.natCast_mul, Semiring.natCast_mul 2 slots, ← Semiring.ofNat_eq_natCast 2]
  exact Std.le_trans first (Std.le_trans second up)

variable [DecidableLE A]

/-- Count a uniform array using its actual centered grade G − E G
before normalization, including equality at either endpoint. -/
theorem array_tail (hn : 0 < n) (hB : 0 < B) (norm : a*((2*B*n^2:Nat):A) = 1)
    (grade : I → A) (rows : List I) (digits : List (Digit A))
    (size : digits.length ≤ B*n^8) (law : (rows.map grade).Perm (outcomes digits)) :
    rows.countP (extreme grade ((n:A)^6)) * 2^(saving n B) ≤ 2*rows.length := by
  obtain ⟨pos,hi⟩ := scale_range hn hB norm
  let z := fun i => a * grade i
  have scaled : (rows.map z).Perm ((outcomes digits).map fun x => a*x) := by
    simpa only [List.map_map, Function.comp_def] using law.map (fun x => a*x)
  have bound := finite_tail z E localExp rows digits (a*(n:A)^6) (Std.le_of_lt pos) hi scaled
  have test : extreme grade ((n:A)^6) = extreme z (a*(n:A)^6) := by
    funext i
    unfold extreme z
    apply decide_eq_decide.mpr
    have mono (u v : A) : a*u ≤ a*v ↔ u ≤ v := by
      refine ⟨fun h => ?_, fun h => OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt pos)⟩
      apply Classical.byContradiction
      intro h'
      have := OrderedRing.mul_lt_mul_of_pos_left (show v < u by grind) pos
      grind
    rw [← Ring.mul_neg, mono, mono]
  rw [test]
  exact binary_bound E localExp (exponent_bound hn hB norm size) bound

end ThinMatmul.FiniteCuts
