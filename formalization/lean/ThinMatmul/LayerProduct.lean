import ThinMatmul.LayerProgram
import ThinMatmul.SpareTensor

/-!
# A full tensor shear as one graded block

Process the innermost digit first and one outer digit per subsequent
step. The number of alternatives is a maximum over digits. The grade
is a sum of centered independent bits on the Cartesian enumeration.
-/
namespace ThinMatmul.Layer
open Lean.Grind Std ThinMatmul.GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} {S T : Type} {P : Nat}

structure Bias (A : Type v) [CommRing A] [LE A] where
  bit : List Bool → Bit A
  balance : ∀ flags, (flags.length:A) * (bit flags).p = (flags.countP id:A)

section FieldBias
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A]

private theorem ratio (l : List Bool) :
    let p := (l.countP id:A) * (l.length:A)⁻¹
    0 ≤ p ∧ p ≤ 1 ∧ (l.length:A) * p = (l.countP id:A) := by
  dsimp only
  by_cases h : l.length = 0
  · rw [List.eq_nil_of_length_eq_zero h]
    simp only [List.length_nil, List.countP_nil, Semiring.natCast_zero, Semiring.zero_mul]
    grind
  have hp := OrderedRing.pos_natCast_of_pos (R := A) _ (Nat.pos_of_ne_zero h)
  have eq : (l.length:A) * ((l.countP id:A) * (l.length:A)⁻¹) = (l.countP id:A) := by
    rw [CommSemiring.mul_left_comm, Field.mul_inv_cancel (by grind), Semiring.mul_one]
  have low := OrderedRing.natCast_nonneg (R := A) (a := l.countP id)
  have high := OrderedRing.natCast_le_natCast_of_le (R := A) _ _
    (show l.countP id ≤ l.length from List.countP_le_length)
  refine ⟨?_,?_,eq⟩
  · apply Classical.byContradiction; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_left
      (show (l.countP id:A)*(l.length:A)⁻¹ < 0 by grind) hp
    grind
  · apply Classical.byContradiction; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_left
      (show 1 < (l.countP id:A)*(l.length:A)⁻¹ by grind) hp
    grind

def fieldBias : Bias A where
  bit l := ⟨_,(ratio (A := A) l).1,(ratio (A := A) l).2.1⟩
  balance l := (ratio (A := A) l).2.2
end FieldBias

variable {A : Type v} [CommRing A] [LE A]

/-- A bit labels each slot. The main edge can stay in place, and all
other edges go backwards from a zero to a one. -/
structure Axis (K : Type u) (S : Type) (P : Nat) where
  rows : Schedule S
  source : S → Bool
  step : Step K S P
  main : ∀ s, (step s).main.1 = s
  rising : ∀ s a, a ∈ (step s).extra → source s = false ∧ source a.1 = true

structure Full (K : Type u) (S : Type) (A : Type v) [CommRing A] [LE A] (P : Nat)
    extends Block K S A P where
  covers : ∀ s, s ∈ rows

namespace Full

def unit : Full K Unit A P where
  rows := [()]
  steps := []
  digits := []
  grade _ := 0
  law := rfl
  outside _ _ := rfl
  main _ h := by cases h
  rising _ h := by cases h
  covers _ := by simp

def inner (f : Step K T P) : Step K (S × T) P := fun z =>
  (f z.2).map (fun i => (z.1,i))

def outer (f : Step K S P) : Step K (S × T) P := fun z =>
  (f z.1).map (fun i => (i,z.2))

variable (bias : Bias A) (a : Axis K S P) (b : Full K T A P)

def digit : Digit A where
  letters := a.rows.entries.map a.source
  bit := bias.bit _
  balance := bias.balance _

def combined (z : S × T) : A := b.grade z.2 + values (digit bias a) (a.source z.1)

def product : Full K (S × T) A P where
  steps := b.steps.map inner ++ [outer a.step]
  rows := a.rows.entries.flatMap fun i => b.rows.map fun j => (i,j)
  digits := digit bias a :: b.digits
  grade := combined bias a b
  covers z := List.mem_flatMap.mpr ⟨z.1,a.rows.covers z.1,
    List.mem_map.mpr ⟨z.2,b.covers z.2,rfl⟩⟩
  law := by
    rw [outcomes, ← b.law, List.map_flatMap]
    simp only [combined, digit, List.flatMap_map, List.map_map, Function.comp_def]
  outside z h := False.elim (h (List.mem_flatMap.mpr ⟨z.1,a.rows.covers z.1,
    List.mem_map.mpr ⟨z.2,b.covers z.2,rfl⟩⟩))
  main f hf z := by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      simp only [combined, inner, Row.map, b.main _ hg]
    · obtain rfl := List.mem_singleton.mp hf
      simp only [combined, outer, Row.map, a.main]
  rising f hf z e he := by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      simp only [combined, b.rising _ hg _ x hx]
      grind
    · obtain rfl := List.mem_singleton.mp hf
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      obtain ⟨low,high⟩ := a.rising _ x hx
      simp only [combined, values, low, high, Bool.false_eq_true, ite_false, ite_true]
      grind

theorem rows_product : (product bias a b).rows.length = a.rows.size * b.rows.length := by
  simp [product, List.length_flatMap, List.map_const', List.sum_replicate_nat, Schedule.size]

variable [CommRing K]

theorem inner_run (l : List (Step K T P)) (x : S × T → K) (i : S) (j : T) :
    Layer.run (l.map inner) x (i,j) = Layer.run l (fun t => x (i,t)) j := by
  induction l generalizing x with
  | nil => rfl
  | cons f fs ih =>
    change Layer.run (fs.map inner) (applyStep (inner f) x) _ = Layer.run fs _ j
    rw [ih]
    have eq : (fun t => applyStep (inner f) x (i,t)) = applyStep f (fun t => x (i,t)) := by
      funext t
      exact Row.eval_map _ _ _
    rw [eq]

theorem run_product :
    (product bias a b).toBlock.run = SpareCopies.kron (applyStep a.step) b.toBlock.run := by
  funext v z
  change Layer.run (b.steps.map inner ++ [outer a.step]) v z = _
  rw [Layer.run_append]
  change ((a.step z.1).map (fun i => (i,z.2))).eval (Layer.run (b.steps.map inner) v) = _
  rw [Row.eval_map]
  unfold SpareCopies.kron
  apply congrArg (a.step z.1).eval
  funext i
  exact inner_run _ _ _ _

end Full
end ThinMatmul.Layer
