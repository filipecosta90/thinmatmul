import ThinMatmul.GradedExpansionWindow
import ThinMatmul.WeightedScanCutoff

/-!
# From the two signed tests to a sparse expansion in Appendix F

For a sequence with parameter τ, the test uses the normalized grade
z = Z/(nτ) and γ = d/n². The scale is restored before counting
increments. This yields a change budget of t + ceil(6td Στ/n)
over the entire family of overlapping sequences.
-/

namespace ThinMatmul.GradedExpansion
open Lean.Grind Std ThinMatmul.WeightedScan ThinMatmul.ScanCost
open ThinMatmul.WeightedRows (words)
attribute [local instance] Semiring.natCast

universe u v
variable {K : Type u} {S I : Type} {t P n d : Nat}
variable {A : Type v} [CommRing A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [OrderedRing A] {γ : A}

structure Test (p : Plan K S t P) (I : Type) (n : Nat) (γ : A) where
  lo : Nat
  hi : Nat
  τ : Nat
  rows : Nat → List I
  z : Nat → I → A
  label : Nat → S → List I
  mem : ∀ j s, lo ≤ j → j ≤ hi → label j s ∈ words (rows j) t
  stop : ∀ j s, lo ≤ j → j ≤ hi →
    label j s ∈ Cutoff.stored (z j) γ (rows j) t → p.stored j s
  assigned : Nat → S → Move P → Nat
  rise : ∀ j s e, e ∈ p.edges j s → lo ≤ j → j+1 ≤ hi →
    ¬p.stored (j+1) s → ¬p.stored j (p.prev j s e) →
    ((n*τ:Nat):A) * value (z j) (label j (p.prev j s e)) =
      ((n*τ:Nat):A) * value (z (j+1)) (label (j+1) s) + (assigned j s e:A)

namespace Test
variable {p : Plan K S t P}

def window (pos : 0 < γ) (f : Test p I n γ) : Window p A where
  lo := f.lo
  hi := f.hi
  width := ((n*f.τ:Nat):A) * (3*(t:A)*γ)
  positive := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) OrderedRing.natCast_nonneg)
      (Std.le_of_lt pos))
  grade j s := ((n*f.τ:Nat):A) * value (f.z j) (f.label j s)
  assigned := f.assigned
  increment := f.rise
  inside := by
    intro j s lo hi live
    have miss : ¬Cutoff.high (f.z j) γ t (f.label j s) := fun h =>
      live (f.stop j s lo hi ((Cutoff.stored_iff _ _ _ _).mpr ⟨f.mem j s lo hi,h⟩))
    unfold Cutoff.high at miss
    have nonneg : (0:A) ≤ ((n*f.τ:Nat):A) := OrderedRing.natCast_nonneg
    have low := OrderedRing.mul_le_mul_of_nonneg_left
      (show -(3*(t:A)*γ) ≤ value (f.z j) (f.label j s) by grind) nonneg
    exact ⟨by grind,OrderedRing.mul_le_mul_of_nonneg_left (by grind) nonneg⟩

def sumTau (tests : List (Test p I n γ)) := (tests.map Test.τ).sum

theorem capacity_eq (pos : 0 < γ) (gap : γ*(n:A)*(n:A) = (d:A)) (tests : List (Test p I n γ)) :
    p.capacity (tests.map (window pos)) * (n:A) = ((6*t*d*sumTau tests:Nat):A) := by
  induction tests with
  | nil => simp [Plan.capacity, sumTau, Semiring.mul_zero, Semiring.zero_mul, Semiring.natCast_zero]
  | cons f fs ih =>
    simp only [Plan.capacity, sumTau, List.map_cons, List.sum_cons, window,
      Semiring.natCast_mul, Semiring.natCast_add, ← Semiring.ofNat_eq_natCast 6] at ih ⊢
    grind

theorem capacity_bound (pos : 0 < γ) (hn : 0 < n) (gap : γ*(n:A)*(n:A) = (d:A))
    (tests : List (Test p I n γ)) :
    p.capacity (tests.map (window pos)) + (t:A) ≤
      ((t + cutoff (6*t*d*sumTau tests) n:Nat):A) := by
  have h := OrderedRing.natCast_le_natCast_of_le (R := A) _ _
    ((cutoff_le_iff (p := 6*t*d*sumTau tests) hn).mp (Nat.le_refl _))
  rw [← capacity_eq pos gap tests, Semiring.natCast_mul] at h
  rw [Semiring.natCast_add]
  apply Classical.byContradiction
  intro bad
  have hn' := OrderedRing.pos_natCast_of_pos (R := A) _ hn
  have := OrderedRing.mul_lt_mul_of_pos_right
    (show (cutoff (6*t*d*sumTau tests) n:A) < p.capacity (tests.map (window pos)) by grind) hn'
  grind

end Test

namespace Plan
variable (p : Plan K S t P) [CommRing K]

/-- Moving each path coefficient to the vector factor leaves the first
forms exactly equal to the entries or stored values supplied by cache. -/
theorem product_expansion (n : Nat) (s : S) (v : S → K) (cache : Nat → S → K)
    (correct : ∀ i r, i = 0 ∨ p.stored i r → cache i r = p.eval v i r) (y : K) :
    sumOn (p.expand n s) (fun z => cache z.depth z.slot * (z.coeff * y)) =
      p.eval v n s * y := by
  rw [← p.read_stops v cache correct n s]
  generalize p.expand n s = l
  induction l with
  | nil => simp [Semiring.zero_mul]
  | cons z l ih =>
    rw [sumOn_cons, sumOn_cons, ih, Semiring.right_distrib]
    grind

/-- Finite sparse term bound for Appendix F, using the exact two-sided
threshold of the weighted tests and charging a single final step. -/
theorem short_products (pos : 0 < γ) (hn : 0 < n) (gap : γ*(n:A)*(n:A) = (d:A))
    (tests : List (Test p I n γ)) (tracks : p.Tracks (tests.map (Test.window pos)))
    (steps : Nat) (s : S) :
    (p.expand steps s).length ≤
      2^t * (2*(steps*P)+1)^(t+cutoff (6*t*d*Test.sumTau tests) n) ∧
    (∀ z ∈ p.expand steps s, z.depth = 0 ∨ p.stored z.depth z.slot) ∧
    ∀ (v : S → K) (cache : Nat → S → K),
      (∀ i r, i = 0 ∨ p.stored i r → cache i r = p.eval v i r) → ∀ y,
      sumOn (p.expand steps s) (fun z => cache z.depth z.slot * (z.coeff * y)) =
        p.eval v steps s * y := by
  have h := p.sparse_expansion _ tracks (Test.capacity_bound pos hn gap tests)
    (x := 2*(steps*P)+1) (n := steps) (by omega) (by omega) s
  exact ⟨h.1,h.2.1,p.product_expansion steps s⟩

end Plan
end ThinMatmul.GradedExpansion
