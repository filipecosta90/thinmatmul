import ThinMatmul.WindowCarrierMap
import ThinMatmul.WindowProfile
import ThinMatmul.WindowPartitionScores
import ThinMatmul.WindowAddresses

/-!
# Windows with different physical partitions

Fix only the global grade, the physical space and the number of
roots. At the start of each window regroup the coordinates by
residue and by the axes outside this window. Different windows
may have different local readers, label types and fiber sizes.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind Std Layer BlockVariance BlockVariance.Reader
open SpareCopies WindowShear WeightedScan GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N r d m : Nat} {S : Type}
    {g : S → A}

structure Reset (K : Type u) [CommRing K] (N r : Nat) (g : S → A) where
  X : Type
  ref : X
  classes : Schedule X
  distinct : classes.entries.Nodup
  readers : X → List (Reader K N)
  count : ∀ x, (readers x).length = r
  part : Partition S (fun x => Space (readers x))
  stage : ∀ x, Stage (readers x)
  together : ∀ x, (stage x).actions.length = (stage ref).actions.length
  offset : X → A
  fixed : ∀ x z, g (part.put x z) =
    centered A (readers x) (coordLabels (roots (readers x)) z) + offset x

namespace Reset
variable (z : Reset K N r g) (bias : Bias A) (h : Nat) (hn : 2 ≤ N)

def action : Op K S := z.part.assemble fun x => Stage.original [z.stage x]

theorem axes_count (x : z.X) : SpareCopies.digits (Stage.axis (z.readers x)) = r := by
  rw [digits_eq]
  simp [Stage.axis,WindowShear.factors,roots,z.count]

def layout := Partition.padded h z.axes_count z.part

private theorem compatible (x : z.X) (i : Cells h (roots (z.readers x))) :
    g ((z.layout h).put x i).2 =
    centered A (z.readers x) (observe h (roots (z.readers x)) i) + z.offset x := by
  change g (z.part.put x (unpack h (Stage.axis (z.readers x)) i).2) = _
  rw [z.fixed]
  have eq (l : List (Reader K N)) (s : Cells h (roots l)) :
      coordLabels (roots l) (unpack h (Stage.axis l) s).2 = observe h (roots l) s := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (fun y => (s.1.2.1,y)) (ih s.2)
  rw [eq]

def bundle : Bundle K (N^5*N^192) (g ∘ Prod.snd) (z.layout (h+1)) where
  ref := z.ref
  grade x := centered A (z.readers x) ∘ observe (h+1) (roots (z.readers x))
  offset := z.offset
  agrees := z.compatible (h+1)
  localRun x := Tape.ofChunk ((z.stage x).compile bias h hn)
  depth x := ((z.stage x).synchronous bias h hn bias h hn (z.stage z.ref)
    ((z.count x).trans (z.count _).symm) (z.together x)).1
  timing x := ((z.stage x).synchronous bias h hn bias h hn (z.stage z.ref)
    ((z.count x).trans (z.count _).symm) (z.together x)).2.2
  charge x := ((z.stage x).synchronous bias h hn bias h hn (z.stage z.ref)
    ((z.count x).trans (z.count _).symm) (z.together x)).2.1

def tape := (z.bundle bias h hn).tape
def moves := (z.stage z.ref).actions.length

theorem length : (z.tape bias h hn).steps.length = 6*r+2+z.moves := by
  refine (z.bundle bias h hn).length.trans ?_
  exact ((z.stage z.ref).profile bias h hn).1.trans (by rw [z.count]; rfl)

theorem cost : budget (z.tape bias h hn).inner = 16 := by
  refine (z.bundle bias h hn).cost.trans ?_
  rw [Bundle.first,bundle]
  dsimp only
  rw [Tape.chunk_sum]
  have e := Stage.eight bias h hn [z.stage z.ref] _ List.mem_cons_self
  rw [e]

theorem visits_eq : visits (z.tape bias h hn).inner = 6*r+10 := by
  refine (z.bundle bias h hn).visits_eq.trans ?_
  change visits (Tape.ofChunk ((z.stage z.ref).compile bias h hn)).inner = _
  rw [Tape.ofChunk,Tape.join_visits,Tape.shears_visits]
  have e := (z.stage z.ref).durations_compile bias h hn
  change (Program.steps _).length + _ + 0 = _
  have eight := Stage.eight bias h hn [z.stage z.ref] _ List.mem_cons_self
  rw [Program.steps,List.length_flatMap,e,eight,z.count]
  simp only [Stage.durations,List.sum_cons,List.sum_nil]
  omega

end Reset
end ThinMatmul.WindowPower
