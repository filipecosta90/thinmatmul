import ThinMatmul.WindowShearVary
import ThinMatmul.WindowShearLaw

/-!
# Size and grades for matrices chosen by all split digits

Changing the matrices independently on every tuple leaves the list
of block layouts unchanged. The last theorem transports the split
grade from the unpadded coordinates through the shears and through
all subsequent correction steps.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Step Bias Program Wire)
universe u v w
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] {P Q : Nat}
    (bias : Bias A) (h : Nat) (l : List (Root K P)) (D : Labels l → Matrices l)

def layout {S : Type} (b : Layer.Block K S A P) :=
  (b.steps.length,b.rows,b.grade,b.digits)

theorem vary_layout :
    (varyBlocks bias h l D).map layout = (blocks bias h l).map layout := by
  have eq (p : Nat) (dir : Bool) :
      layout (varyShear bias h l D p dir).toBlock =
        layout (shear bias h p 1 dir l).toBlock := by
    unfold layout
    rw [vary_steps,shear_steps]
    rfl
  simp only [varyBlocks,blocks,varyRound,matchingBlocks,List.map_append,List.map_cons,
    List.map_nil,eq]

theorem vary_length : (varyBlocks bias h l D).length = 8 := rfl

theorem vary_depth : (Program.steps (varyBlocks bias h l D)).length = 6*l.length + 2 := by
  have eq := congrArg (List.map Prod.fst) (vary_layout bias h l D)
  simp only [List.map_map,Function.comp_def,layout] at eq
  rw [← blocks_depth bias h l]
  simp only [Program.steps,List.length_flatMap,eq]

theorem vary_size (z : Layer.Block K (Cells (h+1) l) A P)
    (hz : z ∈ varyBlocks bias h l D) :
    z.digits.length ≤ max 1 l.length ∧ z.rows.length ≤ (h+1)^l.length * volume l := by
  have mem := List.mem_map_of_mem (f:=layout) hz
  rw [vary_layout] at mem
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
  have b := blocks_size bias h l w hw
  rw [space_eq] at b
  simp only [layout,Prod.mk.injEq] at eq
  rw [← eq.2.1,← eq.2.2.2]
  exact b

theorem vary_blocks_fixed (f : Step K (Cells (h+1) l) P)
    (hf : f ∈ Program.steps (varyBlocks bias h l D)) :
    Fixed (observe (h+1) l) f := by
  obtain ⟨m,hm,hf⟩ := List.mem_flatMap.mp hf
  have one (p : Nat) (hm : m ∈ varyRound bias h l D p) :
      Fixed (observe (h+1) l) f := by
    simp only [varyRound,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with e | e | e | e <;> subst m
    · exact (swaps_fixed h l p).block bias f hf
    · exact vary_fixed bias h l D p true f hf
    · exact vary_fixed bias h l D p false f hf
    · exact vary_fixed bias h l D p true f hf
  rcases List.mem_append.mp hm with hm | hm
  · exact one 0 hm
  · exact one 1 hm

theorem vary_fan (fs : List (Step K (Coords l) Q)) :
    (Program.steps (varyBlocks bias h l D)).length + (lift (h+1) l fs).length =
      6*l.length + 2 + fs.length ∧
    (∀ f ∈ Program.steps (varyBlocks bias h l D), ∀ z,
      ((f z).main :: (f z).extra).length ≤ P+1) ∧
    ∀ f ∈ lift (h+1) l fs, ∀ z, ((f z).main :: (f z).extra).length ≤ Q+1 :=
  ⟨by rw [vary_depth,lift_length],fun f _ z => Nat.succ_le_succ (f z).fit,
    fun f _ z => Nat.succ_le_succ (f z).fit⟩

/-- The shears keep the split grade fixed. Each correction's
default edge preserves that grade and every extra edge raises it. -/
theorem vary_grade {G : Type w} [Add G] [OfNat G 1] (grade : Labels l → G)
    (fs : List (Step K (Coords l) Q))
    (main : ∀ f ∈ fs, ∀ s, grade (coordLabels l (f s).main.1) = grade (coordLabels l s))
    (rises : ∀ f ∈ fs, ∀ s e, e ∈ (f s).extra →
      grade (coordLabels l e.1) = grade (coordLabels l s) + 1) :
    let score := grade ∘ observe (h+1) l
    (∀ f ∈ Program.steps (varyBlocks bias h l D), Fixed score f) ∧
    ∀ g ∈ lift (h+1) l fs, ∀ z, score (g z).main.1 = score z ∧
      ∀ e ∈ (g z).extra, score e.1 = score z + 1 := by
  refine ⟨fun f hf => (vary_blocks_fixed bias h l D f hf).map grade,?_⟩
  have eq := lift_grade (h+1) l fs (grade ∘ coordLabels l) main rises
  simpa only [Function.comp_def,labels_unpack] using eq

end ThinMatmul.WindowShear
