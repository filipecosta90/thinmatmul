import ThinMatmul.WindowBlock

/-!
# Storage tests in a block

Recover the actual source of each inner grade and count all test
times, including common endpoints with their full multiplicity.
-/
namespace ThinMatmul.WindowPower.Tape
open Lean.Grind ThinMatmul.Layer ThinMatmul.WindowShear
universe u v
variable {K : Type u} {S : Type} {P : Nat} {A : Type v} [CommRing A] [LE A] {g : S → A}

def Scores (x : Tape K P g) (ok : Nat → (S → A) → Prop) :=
  ∀ b ∈ x.inner, ok b.τ b.grade

omit [LE A] in
theorem join_scores (x y : Tape K P g) (ok : Nat → (S → A) → Prop)
    (hx : x.Scores ok) (hy : y.Scores ok) : (join x y).Scores ok := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact hx b h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact hy a ha

theorem shears_scores (l : Program K S A P) (fix : ∀ f ∈ Program.steps l, Fixed g f)
    (ok : Nat → (S → A) → Prop) (hl : ∀ a ∈ l, ok 2 a.grade) : (shears l fix).Scores ok := by
  induction l with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons a l ih =>
    rw [shears]
    apply join_scores
    · intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact hl a List.mem_cons_self
    · exact ih _ (fun b hb => hl b (List.mem_cons_of_mem _ hb))

variable (cs : List (Chunk K S A P g))

theorem scores (ok : Nat → (S → A) → Prop) (localLaw : ∀ c ∈ cs, ∀ a ∈ c.inside, ok 2 a.grade) :
    (block cs).Scores ok := by
  induction cs with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons c cs ih =>
    rw [block,ofChunk]
    apply join_scores
    · apply join_scores
      · exact shears_scores _ c.fixed ok (localLaw c List.mem_cons_self)
      · exact fun _ h => False.elim (List.not_mem_nil h)
    · exact ih (fun y hy => localLaw y (List.mem_cons_of_mem _ hy))

theorem interval_scores (τ : Nat) (pos : 0 < τ) (ok : Nat → (S → A) → Prop)
    (outer : ok τ g) (inner : ∀ c ∈ cs, ∀ a ∈ c.inside, ok 2 a.grade) :
    ∀ b ∈ intervals cs τ pos, ok b.τ b.grade := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | h
  · exact outer
  · exact scores cs ok inner b h

omit [LE A] in
theorem join_visits (x y : Tape K P g) :
    visits (join x y).inner = visits x.inner + visits y.inner := by
  have eq : Band.duration ∘ (shift (S := S) (A := A) x.steps.length) = Band.duration := by
    funext b
    simp only [Function.comp_apply,Band.duration,shift]
    omega
  rw [visits,join,List.map_append,List.map_map,eq,List.sum_append]
  rfl

theorem shears_visits (l : Program K S A P) (fix : ∀ f ∈ Program.steps l, Fixed g f) :
    visits (shears l fix).inner = (Program.steps l).length + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [shears,join_visits,ih]
    change (a.steps.length+1) + ((Program.steps l).length+l.length) =
      (a.steps ++ Program.steps l).length + (l.length+1)
    rw [List.length_append]
    omega

theorem block_visits :
    visits (block cs).inner =
      (cs.map fun c => (Program.steps c.inside).length + c.inside.length).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [block,join_visits,ofChunk,join_visits,shears_visits,ih]
    rfl

theorem interval_visits (τ : Nat) (pos : 0 < τ) :
    visits (intervals cs τ pos) = (cs.flatMap Chunk.steps).length + 1 +
      (cs.map fun c => (Program.steps c.inside).length + c.inside.length).sum := by
  rw [← block_steps,← block_visits]
  rfl

end ThinMatmul.WindowPower.Tape
