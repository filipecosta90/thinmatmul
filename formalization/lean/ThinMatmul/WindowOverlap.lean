import ThinMatmul.WindowTape

/-!
# Grading the actual shear and correction rows

Each inner block receives parameter two. This includes the two
permutations, whose extra lists are empty. A window therefore adds
sixteen to the sum of the parameters. It never incurs a second copy
of the outer grade.
-/
namespace ThinMatmul.WindowPower.Tape
open Lean.Grind ThinMatmul.Layer ThinMatmul.WindowShear
universe u v
variable {K : Type u} {S : Type} {P : Nat} {A : Type v} [CommRing A] [LE A] {g : S → A}

def shear (b : Layer.Block K S A P) (fix : ∀ f ∈ b.steps, Fixed g f) : Tape K P g where
  steps := b.steps
  inner := [⟨0,b.steps.length,2,by decide,b.grade,fun _ => true⟩]
  pay _ := false
  law := by
    intro a ha j f hf _ s
    obtain rfl := List.mem_singleton.mp ha
    have m := List.mem_of_getElem? hf
    exact ⟨b.main f m s,b.rising f m s⟩
  ends := by simp
  outer := by
    intro j f hf s
    have r := fix f (List.mem_of_getElem? hf) s
    simpa [Semiring.add_zero] using r
  covered := fun j hj _ => ⟨_,List.mem_singleton_self _,⟨Nat.zero_le _,hj⟩,rfl⟩

def empty : Tape K P g := corrections [] (by simp)

def shears : (l : Program K S A P) → (∀ f ∈ Program.steps l, Fixed g f) → Tape K P g
  | [], _ => empty
  | b::l, fix => join
      (shear b fun f hf => fix f (List.mem_append_left (Program.steps l) hf))
      (shears l fun f hf => fix f (List.mem_append_right b.steps hf))

theorem shears_steps (l : Program K S A P) (fix : ∀ f ∈ Program.steps l, Fixed g f) :
    (shears l fix).steps = Program.steps l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [shears,join,shear,ih,Program.steps,List.flatMap_cons]

theorem shears_sum (l : Program K S A P) (fix : ∀ f ∈ Program.steps l, Fixed g f) :
    budget (shears l fix).inner = 2*l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [shears,sum_join,ih,List.length_cons]
    change 2 + 2*l.length = _
    omega

variable (c : Chunk K S A P g) (cs : List (Chunk K S A P g))

def ofChunk : Tape K P g := join (shears c.inside c.fixed) (corrections c.after c.rising)

theorem chunk_steps : (ofChunk c).steps = c.steps := by
  simp only [ofChunk,join,shears_steps,corrections,Chunk.steps]

theorem chunk_sum : budget (ofChunk c).inner = 2*c.inside.length := by
  rw [ofChunk,sum_join,shears_sum]
  rfl

def block : List (Chunk K S A P g) → Tape K P g
  | [] => empty
  | c::l => join (ofChunk c) (block l)

theorem block_steps : (block cs).steps = cs.flatMap Chunk.steps := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [block,List.flatMap_cons,← ih,← chunk_steps]
    rfl

theorem block_sum (eight : ∀ c ∈ cs, c.inside.length = 8) :
    budget (block cs).inner = 16*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [block,sum_join,chunk_sum,eight c (by simp),
      ih (fun b hb => eight b (List.mem_cons_of_mem _ hb)),List.length_cons]
    omega

def intervals (τ : Nat) (pos : 0 < τ) := (block cs).bands τ pos

theorem block_covered (τ : Nat) (pos : 0 < τ) :
    Covered (cs.flatMap Chunk.steps) (intervals cs τ pos) ∧
    ∀ b ∈ intervals cs τ pos, b.hi ≤ (cs.flatMap Chunk.steps).length := by
  rw [← block_steps]
  exact ⟨(block cs).valid τ pos,(block cs).last τ pos⟩

theorem block_budget (τ : Nat) (pos : 0 < τ) (eight : ∀ c ∈ cs, c.inside.length = 8) :
    budget (intervals cs τ pos) = τ + 16*cs.length := by
  rw [intervals,sum,block_sum cs eight]

end ThinMatmul.WindowPower.Tape
