import ThinMatmul.WindowResetRead
import ThinMatmul.ReaderPolicyGroup

/-!
# Changing partitions with policy-generated local maps

A partition can use a different packed history problem on each
residue class. Equal numbers of roots and possible splits suffice
to synchronize the resulting computations. No local factorization
or list of elementary steps is supplied.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind Std BlockVariance BlockVariance.Reader WindowPower WindowShear SpareCopies
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N r : Nat} {S : Type}
    {g : S → A}

structure WindowData (K : Type u) [CommRing K] (N r : Nat) (g : S → A) where
  X : Type
  ref : X
  classes : Schedule X
  distinct : classes.entries.Nodup
  readers : X → List (Reader K N)
  count : ∀ x, (readers x).length = r
  part : Partition S (fun x => Space (readers x))
  setup : ∀ x, Setup (readers x)
  common : ∀ x, (moves (readers x)).length = (moves (readers ref)).length
  offset : X → A
  fixed : ∀ x z, g (part.put x z) =
    centered A (readers x) (coordLabels (roots (readers x)) z) + offset x

namespace WindowData
variable (W : WindowData K N r g)

def stage (x : W.X) := (W.setup x).control.stage _ (W.setup x).control.ordered

theorem countActions (x : W.X) : (W.stage x).actions.length = (moves (W.readers x)).length := by
  rw [stage,Control.stage,List.length_map,Control.size]

def reset : Reset K N r g where
  X := W.X
  ref := W.ref
  classes := W.classes
  distinct := W.distinct
  readers := W.readers
  count := W.count
  part := W.part
  stage := W.stage
  together x := by rw [W.countActions x,W.countActions W.ref,W.common]
  offset := W.offset
  fixed := W.fixed

theorem actions : W.reset.moves = (moves (W.readers W.ref)).length := W.countActions _

def keep : Op K S := W.part.assemble (fun x => (W.setup x).keep)
def summed : Op K S := W.part.assemble (fun x => (W.setup x).summed)

theorem restrict (v : Vec K S) (x : W.X) :
    W.reset.action v ∘ W.part.put x =
    (W.setup x).control.product (W.setup x).control.calendar (v ∘ W.part.put x) := by
  have eq := W.part.restrict (fun x => Stage.original [W.stage x]) v x
  refine eq.trans ?_
  rw [Stage.original,Stage.original,Function.id_comp,stage,Control.original]
  rfl

theorem mask : W.reset.action ∘ W.keep = W.summed := by
  funext v
  apply funext
  refine W.part.all_slots ?_
  intro x i
  let s := W.setup x
  have eq := W.restrict (W.keep v) x
  rw [keep,W.part.restrict,s.partition] at eq
  have all := s.on_sum (PackedHistory.all s.batches) id
    (fun w => s.isolate w (v ∘ W.part.put x)) (fun w _ => s.isolated w _)
  exact congrFun (eq.trans (all.trans (W.part.restrict (fun x => (W.setup x).summed) v x).symm)) i

theorem supported (v : Vec K S)
    (valid : ∀ x z, v (W.part.put x z) ≠ 0 → ∃ w,
      (W.setup x).Valid (coordLabels (roots (W.readers x)) z) w) :
    W.reset.action v = W.summed v := by
  have eq : W.keep v = v := by
    funext s
    rw [keep,Partition.assemble,Setup.keep]
    split
    · rw [Function.comp_apply,W.part.right]
    · rename_i bad
      symm
      apply Classical.byContradiction
      intro nz
      obtain ⟨w,hw⟩ := valid (W.part.get s).1 (W.part.get s).2 (by rw [W.part.right]; exact nz)
      have matchEq := recover_exact _ _ _ _ _ _ hw
      apply bad
      rw [Setup.decision,matchEq]; rfl
  exact (congrArg W.reset.action eq.symm).trans (congrFun W.mask v)

end WindowData
end ThinMatmul.ReaderPolicy
