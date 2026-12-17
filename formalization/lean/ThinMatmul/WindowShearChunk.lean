import ThinMatmul.WindowShearBounds
import ThinMatmul.WindowShearWiden

/-!
# A graded window with a common fan-in bound

The inner program has its own shear grades and keeps every split
digit fixed. Its following corrections use the enclosing split grade.
Both now act on exactly the same padded slots with the same row type.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Step Program Wire Bias)
universe u v
variable {K : Type u} {A : Type v} [CommRing A] [LE A] {S : Type} {P Q : Nat}

structure Chunk (K : Type u) (S : Type) (A : Type v) [CommRing A] [LE A]
    (P : Nat) (grade : S → A) where
  inside : Program K S A P
  after : List (Step K S P)
  fixed : ∀ f ∈ Program.steps inside, Fixed grade f
  rising : ∀ f ∈ after, ∀ s, grade (f s).main.1 = grade s ∧
    ∀ e ∈ (f s).extra, grade e.1 = grade s + 1

namespace Chunk
variable {grade : S → A} (c : Chunk K S A P grade)

def steps := Program.steps c.inside ++ c.after

theorem run [CommRing K] (v : Vec K S) :
    Layer.run c.steps v = Layer.run c.after (Program.run c.inside v) :=
  Layer.run_append _ _ _

end Chunk

variable [CommRing K] (bias : Bias A) (h : Nat) (l : List (Root K P))
    (D : Labels l → Matrices l) (grade : Labels l → A)
    (fs : List (Step K (Coords l) Q))
    (main : ∀ f ∈ fs, ∀ s, grade (coordLabels l (f s).main.1) = grade (coordLabels l s))
    (rises : ∀ f ∈ fs, ∀ s e, e ∈ (f s).extra →
      grade (coordLabels l e.1) = grade (coordLabels l s) + 1)
    (b : P ≤ Q)

def chunk : Chunk K (Cells (h+1) l) A Q (grade ∘ observe (h+1) l) where
  inside := widenProgram b (varyBlocks bias h l D)
  after := lift (h+1) l fs
  fixed := widenProgram_fixed b (vary_grade bias h l D grade fs main rises).1
  rising := (vary_grade bias h l D grade fs main rises).2

theorem chunk_steps :
    (chunk bias h l D grade fs main rises b).steps =
      widenSteps b (Program.steps (varyBlocks bias h l D)) ++ lift (h+1) l fs := by
  rw [Chunk.steps,chunk,widenProgram_steps]

theorem chunk_run (v : Vec K (Cells (h+1) l)) :
    Layer.run (chunk bias h l D grade fs main rises b).steps v =
      Layer.run (lift (h+1) l fs) (Program.run (varyBlocks bias h l D) v) := by
  rw [Chunk.run,chunk,widenProgram_run]

theorem chunk_copies (v : Vec K (Cells h l)) :
    let f := factors l
    let x := Wire.eval (Wire.pads h f) v
    let y := Layer.run (chunk bias h l D grade fs main rises b).steps x
    (∀ j, readCopy (h+1) f (widen h (digits f) j) y =
      Layer.run fs (varyTensor l D (readCopy h f j v))) ∧
    (∀ j, spare h (digits f) j → readCopy (h+1) f j y = (fun _ => 0)) := by
  dsimp only
  rw [chunk_run]
  exact varyFollowPad bias h l D fs v

end ThinMatmul.WindowShear
