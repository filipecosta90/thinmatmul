import ThinMatmul.WindowBlock
import ThinMatmul.BlockVarianceScore
import ThinMatmul.ReaderResidueFiber

/-!
# A block of concrete reader windows on one root

All windows use the same physical addresses. The local chart of the
active rectangle may vary with the prefix, the digit and the window.
The spare address is initialized once and is zero at every boundary.
-/
namespace ThinMatmul.Window.Split
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.SpareCopies ThinMatmul.WindowShear
open ThinMatmul.ReaderResidue (Digits Shape Fiber)
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N m : Nat}
    {D : Digits N m} {p : D.Labels → Shape N}

abbrev Physical (h : Nat) (p : D.Labels → Shape N) := Place (h+1) (Sigma (Point p))

def score (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] (h : Nat) (p : D.Labels → Shape N)
    (z : Physical h p) := D.centeredScore A z.1.2.1

abbrev Chunks (K : Type u) (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] (h : Nat) (p : D.Labels → Shape N) :=
  Chunk K (Physical h p) A (N^5*N^192) (score A h p)

theorem fit (hN : 2 ≤ N) : N^192 ≤ N^5*N^192 :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

variable (bias : Bias A) (h : Nat) (hN : 2 ≤ N) (l : List (Split K p))

def reader : Chunks K A h p where
  inside := widenProgram (fit hN) (WindowShear.blocks bias h [root hN l])
  after := parallel (h+1) (corrections hN l)
  fixed := widenProgram_fixed _ fun f hf =>
    (blocks_fixed bias h [root hN l] f hf).map (fun z => D.centeredScore A z.1)
  rising := by
    intro g hg z
    obtain ⟨f,hf,r⟩ := parallel_edges _ _ _ hg
    have hg := centered_grades (A := A) hN l f hf z.1.2
    rw [← r z] at hg
    refine ⟨hg.1,?_⟩
    intro e he
    exact hg.2 (e.1.1.2,e.2) (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem eight : (reader bias h hN l).inside.length = 8 := by
  erw [reader,widenProgram_length]
  rfl

theorem reader_depth : (reader bias h hN l).steps.length = 8 + l.length := by
  erw [Chunk.steps,List.length_append,reader,widenProgram_depth]
  exact cost hN l bias h

def initial (v : Fin h × Sigma (Point p) → K) : Physical h p → K := fun z => pad v z.1

theorem reader_run (v : Fin h × Sigma (Point p) → K) :
    Layer.run (reader bias h hN l).steps (initial h v) =
    initial h (repeatMap (original l) v) := by
  erw [Chunk.run,reader,widenProgram_run]
  funext z
  obtain ⟨⟨j,s⟩,⟨⟩⟩ := z
  have eq := padded hN l bias h v j s
  dsimp only at eq
  rw [Wire.pads_eq] at eq
  exact eq

variable (ls : List (List (Split K p)))

def readers := ls.map (reader bias h hN)

theorem readers_eight : ∀ c ∈ readers bias h hN ls, c.inside.length = 8 := by
  intro c hc
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hc
  exact eight _ _ _ _

def rows := (readers bias h hN ls).flatMap Chunk.steps

theorem rows_length : (rows bias h hN ls).length = 8*ls.length + ls.flatten.length := by
  induction ls with
  | nil => rfl
  | cons b bs ih =>
    simp only [rows,readers,List.map_cons,List.flatMap_cons,List.length_append,
      reader_depth,List.length_cons,List.flatten_cons] at *
    omega

theorem run_block (v : Fin h × Sigma (Point p) → K) :
    Layer.run (rows bias h hN ls) (initial h v) =
      initial h (repeatMap (original ls.reverse.flatten) v) := by
  have combine (a b : List (Split K p)) : original (a++b) = original a ∘ original b := by
    induction a with
    | nil => rfl
    | cons c a ih => rw [List.cons_append,original,ih,original]; rfl
  induction ls generalizing v with
  | nil => rfl
  | cons b bs ih =>
    change Layer.run ((reader bias h hN b).steps ++ rows bias h hN bs) _ = _
    rw [Layer.run_append,reader_run,ih,List.reverse_cons,List.flatten_append,combine]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    rfl

/-- No matrix or support witnesses are needed for these splits. -/
def fromFibers (K : Type u) [CommRing K] (f : ∀ i, Fiber D i p) : List (Split K p) :=
  (List.finRange m).map (fun i => (f i).split K)

theorem fromFibers_length (K : Type u) [CommRing K] (f : ∀ i, Fiber D i p) :
    (fromFibers K f).length = m := by rw [fromFibers,List.length_map,List.length_finRange]

end ThinMatmul.Window.Split
