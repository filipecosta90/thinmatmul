import ThinMatmul.PackedFourierXLift
import ThinMatmul.WindowTests

/-! Convert each tensor shear block into one charged interval.
Every non-wiring interval uses the same padded cell schedule. -/
namespace ThinMatmul.PackedFourier.X
open Lean.Grind Layer SpareCopies WindowPower
universe u v
variable {K : Type u} {A : Type v} [CommRing A] [LE A] {P τ : Nat} {S : Type}

def bands (p : Program K S A P) (ht : 0 < τ) : List (Band S A) :=
  (Program.pieces p 0).map fun z =>
    ⟨z.1,z.1+z.2.steps.length,τ,ht,z.2.grade,fun _ => true⟩

variable (p : Program K S A P) (ht : 0 < τ)

theorem covered : Covered (Program.steps p) (bands p ht) := by
  constructor
  · intro b hb j f hf active i
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    have hit := Program.piece_step p 0 z hz j (by rw [Nat.zero_add];exact active.1)
      (by rw [Nat.zero_add];exact active.2) f hf
    exact ⟨z.2.main f hit i,z.2.rising f hit i⟩
  · intro j hj
    obtain ⟨z,hz,h1,h2⟩ := Program.step_piece p 0 j _ (List.getElem?_eq_getElem hj)
    simp only [Nat.zero_add] at h1 h2
    exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,⟨h1,h2⟩,rfl⟩

theorem budget_eq : budget (bands p ht) = p.length*τ := by
  have e : (Program.pieces p 0).length = p.length := by
    simpa using congrArg List.length (Program.pieces_blocks p 0)
  simp [bands,budget,List.map_const',List.sum_replicate_nat,Function.comp_def,e]

theorem deadline : ∀ b ∈ bands p ht, b.hi ≤ (Program.steps p).length := by
  intro b hb
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  suffices ∀ p : Program K S A P, ∀ j z, z ∈ Program.pieces p j →
      z.1+z.2.steps.length ≤ j+(Program.steps p).length by
    simpa only [Nat.zero_add] using this p 0 z hz
  intro l
  induction l with
  | nil => simp [Program.pieces]
  | cons a l ih =>
    intro j z mem
    change _ ≤ j+(a.steps ++ Program.steps l).length
    rw [List.length_append]
    rcases List.mem_cons.mp mem with rfl|h
    · simp
    · have := ih _ z h
      omega

theorem from_block {b : Band S A} (hb : b ∈ bands p ht) :
    b.τ = τ ∧ ∃ u ∈ p, b.grade = u.grade := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  refine ⟨rfl,z.2,?_,rfl⟩
  exact Program.pieces_blocks p 0 ▸ (List.mem_map_of_mem (f := Prod.snd) hz)

variable [CommRing K] (bias : Bias A) (h : Nat) (l : List (SpareCopies.Factor K)) (s : Support l P)

theorem canonical_rows (u : Nat) (dir : Bool) :
    (shear bias h u 1 dir l s).rows = (Layout.cellSchedule h l).entries := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases dir <;> simp only [shear,Full.product,ih,Layout.cellSchedule,
      channel,Bool.false_eq_true,ite_false,ite_true,up,down] <;> rfl

theorem grade_cases {b : Band (cells (h+1) l) A}
    (hb : b ∈ bands (blocks bias h 1 l s) ht) :
    b.τ = τ ∧ ((∀ i, b.grade i = 0) ∨
    ∃ digits : List (GradedMoments.Digit A), digits.length = l.length ∧
      (Layout.cellSchedule h l).entries.map b.grade = GradedMoments.outcomes digits) := by
  obtain ⟨e,z,hz,eq⟩ := from_block _ ht hb
  refine ⟨e,?_⟩
  rw [eq]
  have main (u : Nat) (hz : z ∈ matchingBlocks bias h 1 l s u) :
      (∀ i, z.grade i = 0) ∨ ∃ digits : List (GradedMoments.Digit A), digits.length = l.length ∧
        (Layout.cellSchedule h l).entries.map z.grade = GradedMoments.outcomes digits := by
    have v (dir : Bool) : (Layout.cellSchedule h l).entries.map (shear bias h u 1 dir l s).grade =
        GradedMoments.outcomes (shear bias h u 1 dir l s).digits := by
      rw [← canonical_rows bias h l s u dir]
      exact (shear bias h u 1 dir l s).law
    simp only [matchingBlocks,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact .inl (fun _ => rfl)
    · exact .inr ⟨_,shear_bits ..,v true⟩
    · exact .inr ⟨_,shear_bits ..,v false⟩
    · exact .inr ⟨_,shear_bits ..,v true⟩
  exact (List.mem_append.mp hz).elim (main 0) (main 1)

end ThinMatmul.PackedFourier.X
