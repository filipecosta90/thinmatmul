import ThinMatmul.GradedMoments
import ThinMatmul.WeightedScanCutoff

/-!
# Exact finite slot distributions

A digit lists one grade bit per possible letter, with repetitions
representing bias. The normalized grade multiset of an array is
the Cartesian product of its digits, up to permutation. Distinct
arrays can use unrelated biases and numbers of digits.
-/

namespace ThinMatmul.GradedMoments
open Lean.Grind Std ThinMatmul.WeightedScan
attribute [local instance] Semiring.natCast
universe v
variable {I : Type} {A : Type v} [CommRing A] [LE A]

structure Digit (A : Type v) [CommRing A] [LE A] where
  bit : Bit A
  letters : List Bool
  balance : ((letters.length:A) * bit.p) = (letters.countP id:A)

def values (b : Digit A) (flag : Bool) := if flag then 1-b.bit.p else -b.bit.p

def outcomes : List (Digit A) → List A
  | [] => [0]
  | b::l => b.letters.flatMap fun flag => (outcomes l).map fun x => x + values b flag

theorem outcomes_size (b : Digit A) (l : List (Digit A)) :
    (outcomes (b::l)).length = b.letters.length * (outcomes l).length := by
  simp [outcomes, List.length_flatMap, List.map_const', List.sum_replicate_nat]

omit [LE A] in
theorem append_sum (l r : List A) : (l++r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp [AddCommMonoid.zero_add]
  | cons x l ih =>
    rw [List.cons_append, List.sum_cons, ih, List.sum_cons, Semiring.add_assoc]

omit [LE A] in
theorem perm_sum (l r : List A) (perm : l.Perm r) : l.sum = r.sum := by
  induction perm with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap a b l => simp only [List.sum_cons]; grind
  | trans _ _ h k => exact h.trans k

omit [LE A] in
private theorem split_sum (l : List Bool) (f : Bool → List A) :
    (l.flatMap f).sum =
      ((l.length:A) - (l.countP id:A)) * (f false).sum + (l.countP id:A) * (f true).sum := by
  induction l with
  | nil => simp; grind
  | cons b l ih =>
    rw [List.flatMap_cons, append_sum, ih, List.countP_cons, List.length_cons]
    cases b <;> simp only [id_eq, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero,
      Semiring.natCast_succ] <;> grind

theorem outcomes_expect (l : List (Digit A)) (f : A → A) :
    ((outcomes l).map f).sum = ((outcomes l).length:A) * expect (l.map Digit.bit) f := by
  induction l generalizing f with
  | nil => simp [outcomes, expect, Semiring.natCast_one, Semiring.one_mul, Semiring.add_zero]
  | cons b l ih =>
    rw [outcomes_size, outcomes, List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
    rw [split_sum, ← b.balance, ih, ih, Semiring.natCast_mul, List.map_cons, expect]
    simp only [values, Bool.false_eq_true, ite_true, ite_false]
    grind

/-- A union of finite arrays. The variance allowance γ applies to each
array separately. Zero scores outside the current sequence can be
included without introducing artificial digit choices. -/
inductive Distributed (z : I → A) (γ : A) : List I → Prop where
  | zero (rows : List I) (h : ∀ i ∈ rows, z i = 0) : Distributed z γ rows
  | array (rows : List I) (digits : List (Digit A)) (a : A)
      (lo : 0 ≤ a) (hi : a ≤ 1)
      (small : a^2 * variance (digits.map Digit.bit) ≤ γ)
      (law : (rows.map z).Perm ((outcomes digits).map fun x => a*x)) :
      Distributed z γ rows
  | append {l r : List I} (hl : Distributed z γ l) (hr : Distributed z γ r) :
      Distributed z γ (l++r)
  | perm {l r : List I} (h : Distributed z γ l) (eq : l.Perm r) : Distributed z γ r

variable [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

theorem scaled_variance {a γ : A} {n τ d : Nat} {bits : List (Bit A)}
    (norm : a*(n:A)*(τ:A) = 1) (gap : γ*(n:A)*(n:A) = (d:A))
    (bound : variance bits ≤ (d:A)*(τ:A)^2) :
    a^2 * variance bits ≤ γ := by
  have nn : 0 ≤ a^2 := by
    by_cases h : 0 ≤ a
    · have := OrderedRing.mul_nonneg h h; grind
    · have h' : 0 ≤ -a := by grind
      have := OrderedRing.mul_nonneg h' h'
      grind
  have up := OrderedRing.mul_le_mul_of_nonneg_left bound nn
  have eq : a^2 * ((d:A)*(τ:A)^2) = γ := by
    rw [← gap]
    calc
      _ = γ * (a*(n:A)*(τ:A))^2 := by grind
      _ = _ := by rw [norm]; grind
  rw [eq] at up
  exact up

theorem from_grades {z : I → A} {rows : List I} {digits : List (Digit A)}
    {a γ : A} {n τ d : Nat} (hn : 0 < n) (hτ : 0 < τ)
    (norm : a*(n:A)*(τ:A) = 1) (gap : γ*(n:A)*(n:A) = (d:A))
    (bound : variance (digits.map Digit.bit) ≤ (d:A)*(τ:A)^2)
    (law : (rows.map z).Perm ((outcomes digits).map fun x => a*x)) :
    Distributed z γ rows := by
  have hp := OrderedRing.pos_natCast_of_pos (R := A) (n*τ) (Nat.mul_pos hn hτ)
  have ge := OrderedRing.natCast_le_natCast_of_le (R := A) 1 (n*τ) (Nat.mul_pos hn hτ)
  rw [Semiring.natCast_one, Semiring.natCast_mul] at ge
  rw [Semiring.natCast_mul] at hp
  have lo : 0 ≤ a := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_lt_mul_of_pos_right (show a < 0 by grind) hp
    grind
  have hi : a ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left ge lo
    grind
  exact .array rows digits a lo hi (scaled_variance norm gap bound) law

variable {z : I → A} {γ : A} {rows : List I}
variable (E : Exponential A) (localExp : LocalBounds E)
include localExp

/-- The two signed one-factor moments in the short-list argument
follow from independent digit lists, averaged over all arrays. -/
theorem signed_moment (pos : 0 ≤ γ) (law : Distributed z γ rows) (b : Bool) :
    mass (Cutoff.signed z b) E rows ≤ (rows.length:A) * E.e γ := by
  induction law with
  | zero l h =>
    have eq : mass (Cutoff.signed z b) E l = (l.length:A) * E.e 0 := by
      induction l with
      | nil => simp [mass, Semiring.natCast_zero, Semiring.zero_mul]
      | cons i l ih =>
        have tail := ih fun j hj => h j (List.mem_cons_of_mem i hj)
        have zi : Cutoff.signed z b i = 0 := by
          unfold Cutoff.signed; rw [h i List.mem_cons_self]; split <;> grind
        change E.e (Cutoff.signed z b i) + mass (Cutoff.signed z b) E l = _
        rw [zi, tail, List.length_cons, Semiring.natCast_succ]
        grind
    rw [eq]
    exact OrderedRing.mul_le_mul_of_nonneg_left (E.mono pos) OrderedRing.natCast_nonneg
  | array l digits a lo hi small eq =>
    let f := fun x => E.e (if b then x else -x)
    let c := if b then a else -a
    have identity : mass (Cutoff.signed z b) E l =
        (l.length:A) * expect (digits.map Digit.bit) (fun x => E.e (c*x)) := by
      have perm := perm_sum _ _ (eq.map f)
      have len : l.length = (outcomes digits).length := by simpa using eq.length_eq
      have fx : (fun x => f (a*x)) = (fun x => E.e (c*x)) := by
        funext x
        unfold f c
        cases b <;> simp [Ring.neg_mul]
      simp only [List.map_map, Function.comp_def, fx] at perm
      rw [outcomes_expect, ← len] at perm
      exact perm
    rw [identity]
    apply OrderedRing.mul_le_mul_of_nonneg_left _ OrderedRing.natCast_nonneg
    have e := moment E localExp (digits.map Digit.bit)
      (show -1 ≤ c by unfold c; split <;> grind) (show c ≤ 1 by unfold c; split <;> grind)
    exact Std.le_trans e (E.mono (by rw [show c^2 = a^2 by unfold c; split <;> grind]; exact small))
  | append hl hr il ir =>
    rw [mass, List.map_append, append_sum, List.length_append, Semiring.natCast_add,
      Semiring.right_distrib]
    exact OrderedAdd.add_le_add il ir
  | perm h eq ih =>
    rw [mass, ← perm_sum _ _ (eq.map _), ← eq.length_eq]
    exact ih

end ThinMatmul.GradedMoments
