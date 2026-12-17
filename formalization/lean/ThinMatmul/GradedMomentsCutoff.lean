import ThinMatmul.GradedMomentsArray

/-!
# Applying the finite bit estimate

The two-sided tail bound in Appendix D of the finite formula companion uses one slot at a time.
The short-list cutoff in Appendix H uses t simultaneous slots, with
one packet code across the two signs.
-/

namespace ThinMatmul.GradedMoments
open Lean.Grind Std ThinMatmul.WeightedScan ThinMatmul.WeightedRows
open ThinMatmul.ScanCircuit (matrix coeff sumOn)
open ThinMatmul.Transpose (Network)
attribute [local instance] Semiring.natCast

universe u v
variable {I J : Type} {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [OrderedRing A] [DecidableLE A]
variable {K : Type u} [CommRing K] {t L : Nat} {γ R : A}

def extreme (z : I → A) (q : A) (i : I) : Bool := decide (q ≤ z i ∨ z i ≤ -q)

variable (z : I → A) (E : Exponential A)

private theorem two_sides (rows : List I) (q : A) :
    (rows.countP (extreme z q):A) * E.e q ≤
      mass (Cutoff.signed z true) E rows + mass (Cutoff.signed z false) E rows := by
  induction rows with
  | nil => simp [mass, Semiring.natCast_zero, Semiring.zero_mul, Semiring.add_zero, Std.le_refl]
  | cons i l ih =>
    have pos := E.nonneg (z i)
    have neg := E.nonneg (-z i)
    have increment : (if extreme z q i then E.e q else 0) ≤ E.e (z i) + E.e (-z i) := by
      split
      · rename_i high
        rcases _root_.of_decide_eq_true high with h | h
        · have := E.mono h; grind
        · have := E.mono (show q ≤ -z i by grind); grind
      · grind
    have left : mass (Cutoff.signed z true) E (i::l) =
        E.e (z i) + mass (Cutoff.signed z true) E l := rfl
    have right : mass (Cutoff.signed z false) E (i::l) =
        E.e (-z i) + mass (Cutoff.signed z false) E l := rfl
    rw [left, right, List.countP_cons]
    split at increment
    · rename_i yes
      rw [ite_eq_left yes, Semiring.natCast_succ]
      grind
    · rename_i no
      rw [ite_eq_right no, Nat.add_zero]
      grind

variable (localExp : LocalBounds E)
include localExp

/-- The fraction of slots with |Z| ≥ q w is at most 2e^(γ−q), where
z = Z/w and γ bounds Var(Z)/w² in each array. -/
theorem two_sided_tail (rows : List I) (q : A) (pos : 0 ≤ γ)
    (law : Distributed z γ rows) :
    (rows.countP (extreme z q):A) ≤ 2*(rows.length:A)*E.e (γ-q) := by
  have bound := Std.le_trans (two_sides z E rows q)
    (OrderedAdd.add_le_add (signed_moment E localExp pos law true)
      (signed_moment E localExp pos law false))
  have h := OrderedRing.mul_le_mul_of_nonneg_right bound (E.nonneg (-q))
  rw [Semiring.mul_assoc, ← E.add, show q + -q = 0 by grind, E.zero, Semiring.mul_one,
    Semiring.right_distrib, Semiring.mul_assoc, ← E.add, show γ + -q = γ-q by grind] at h
  grind

/-- In the finite construction, counting the bits alone bounds the
variance. No equal-bias condition is needed. -/
theorem finite_tail (rows : List I) (digits : List (Digit A)) (q : A)
    {a : A} (lo : 0 ≤ a) (hi : a ≤ 1)
    (law : (rows.map z).Perm ((outcomes digits).map fun x => a*x)) :
    (rows.countP (extreme z q):A) ≤ 2*(rows.length:A)*E.e (a^2*(digits.length:A)-q) := by
  have nn := OrderedRing.mul_nonneg lo lo
  have sq : 0 ≤ a^2 := by grind
  have v := (variance_range (digits.map Digit.bit)).2
  rw [List.length_map] at v
  exact two_sided_tail z E localExp rows q
    (OrderedRing.mul_nonneg sq OrderedRing.natCast_nonneg)
    (.array rows digits a lo hi (OrderedRing.mul_le_mul_of_nonneg_left v sq) law)

/-- Both signed tests in Appendix H derived from the finite slot law
and per-array variance, including the direct t=1 case. -/
theorem cutoff_from_bits [DecidableEq I] [DecidableEq J] (N : Network K J I)
    (pos : 0 < γ) (hγ : γ ≤ R) (cap : ∀ b i, Cutoff.score z γ b i ≤ R) (ht : 0 < t)
    (law : Distributed z γ N.outputs.entries)
    (few : 1 < t → (N.outputs.size:A) * E.e (-γ) * 2 ≤ (N.inputs.size:A))
    (hL : 0 < L) (base : N.cost ≤ N.inputs.size * L) :
    ((Cutoff.stored z γ N.outputs.entries t).length:A) * E.e ((t:A)*γ) ≤
      2 * ((N.outputs.size:A)*E.e (-γ))^t ∧
    ∃ c : Code K γ R t, ∀ B ≥ t,
      (Cutoff.cost z γ N c B : A)*γ ≤ ((2*100*16*2305*B*N.inputs.size^t*L : Nat) : A)*R ∧
      ∀ (X : Fin B → List J → K) (i : Fin B) (x : List I), x.length = t →
        Cutoff.high z γ t x → Cutoff.evaluate z γ N c X i x =
          sumOn (words N.inputs.entries t) (fun y => coeff (matrix N) x y * X i y) :=
  Cutoff.cutoff_test z γ E N pos hγ cap ht
    (signed_moment E localExp (Std.le_of_lt pos) law) few hL base

end ThinMatmul.GradedMoments
