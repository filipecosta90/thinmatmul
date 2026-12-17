import ThinMatmul.WindowExecution
import ThinMatmul.WindowOverlap
import ThinMatmul.WindowFactor
import ThinMatmul.WindowStorageSlots

/-!
# From a reader window to the short list

The first theorem takes row charts with the earlier-diagonal
factorizations, checks a single-root condition for each diagonal and
constructs the actual padded program. The second theorem applies to
any number of these windows sharing a slot layout and a block grade.
-/
namespace ThinMatmul.Window.Sequence
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies ThinMatmul.WindowShear
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A]
    {P Q : Nat} {roots : List (Root K P)}
    {l : List (Action K (Coords roots))}
    {R : Coords roots → Coords roots → Prop}

theorem build (d : Sequence P Q R [] l) (bias : Bias A) (h : Nat) (pos : 0 < Q)
    (grade : Labels roots → A)
    (rise : ∀ s t, R s t → grade (coordLabels roots t) = grade (coordLabels roots s) + 1)
    (each : ∀ a ∈ l, a.diag = id ∨
      ∃ (b : Root K P) (i : Site b roots) (D : Labels roots → Diagonal K b.I),
        a.diag = i.update D) :
    ∃ c : Chunk K (Cells (h+1) roots) A (Q*P) (grade ∘ observe (h+1) roots),
      c.inside.length = 8 ∧ c.steps.length = 6*roots.length + 2 + l.length ∧
      ∀ v : Vec K (Cells h roots),
        let f := factors roots
        let x := Wire.eval (Wire.pads h f) v
        let y := Layer.run c.steps x
        (∀ j, readCopy (h+1) f (widen h (digits f) j) y =
          compose (l.map Action.full) (readCopy h f j v)) ∧
        (∀ j, spare h (digits f) j → readCopy (h+1) f j y = (fun _ => 0)) := by
  obtain ⟨D,diag⟩ := factor_single roots l each
  have main : ∀ f ∈ d.program, ∀ s,
      grade (coordLabels roots (f s).main.1) = grade (coordLabels roots s) := by
    intro f hf s
    rw [(d.edges f hf s).1]
  have extra : ∀ f ∈ d.program, ∀ s e, e ∈ (f s).extra →
      grade (coordLabels roots e.1) = grade (coordLabels roots s) + 1 :=
    fun f hf s e he => rise _ _ ((d.edges f hf s).2 e he)
  have b : P ≤ Q*P := Nat.le_mul_of_pos_left P pos
  refine ⟨chunk bias h roots D grade d.program main extra b,?_,?_,?_⟩
  · rw [chunk,widenProgram_length,vary_length]
  · rw [chunk_steps,List.length_append,widenSteps_length,vary_depth,lift_length,d.size]
  · intro v
    obtain ⟨live,unused⟩ := chunk_copies bias h roots D grade d.program main extra b v
    refine ⟨fun j => ?_,unused⟩
    exact (live j).trans (by rw [← diag]; exact d.run _)

end ThinMatmul.Window.Sequence

namespace ThinMatmul.WindowPower
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.GradedExpansion ThinMatmul.WindowShear
open ThinMatmul.ScanCost (cutoff)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {S : Type} {P : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] {n d : Nat} {g : S → A}

theorem block_expansion (cs : List (Chunk K S A P g)) (eight : ∀ c ∈ cs, c.inside.length = 8)
    (all : Schedule S) (t τ : Nat) (hτ : 0 < τ) (γ : A) (hn : 0 < n) (pos : 0 < γ)
    (gap : γ*(n:A)*(n:A) = (d:A)) (s : Tuple S t) :
    let l := cs.flatMap Chunk.steps
    let bs := Tape.intervals cs τ hτ
    let terms := (checked l bs t γ n).expand l.length s
    terms.length ≤ 2^t * (2*(l.length*P)+1)^(t+cutoff (6*t*d*(τ+16*cs.length)) n) ∧
    (∀ z ∈ terms, z.depth = 0 ∨ (z.depth,z.slot) ∈ cacheSlots bs all t γ n) ∧
    ∀ (x : Tuple S t → K) (y : K),
      Plan.sumOn terms (fun z => cache l t x z.depth z.slot * (z.coeff * y)) =
        power (Layer.run l) t x s * y := by
  obtain ⟨valid,last⟩ := Tape.block_covered cs τ hτ
  have a := short _ _ all t γ hn pos gap valid last s
  rw [Tape.block_budget cs τ hτ eight] at a
  exact ⟨a.1,cacheSlots_term _ _ all t γ n _ s,a.2.2⟩

end ThinMatmul.WindowPower
