import ThinMatmul.WindowDigit
import ThinMatmul.WindowSequence
import ThinMatmul.WindowShearLift

/-!
# Execution on reserved copies

Execute the diagonal product by two signed swaps and six shear
layers. On the same padded slots, execute the corrections in reverse
order. Live copies recover the original window and spare copies
return to zero.
-/
namespace ThinMatmul.Window
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies
open ThinMatmul.WindowShear
open ThinMatmul.ReaderResidue (Digits Shape parts)
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A]
    {N m P Q : Nat} {D : Digits N m}

namespace Split
variable {p : D.Labels → Shape N} [DecidableEq (Sigma (Point p))]
    (hN : 2 ≤ N) (l : List (Split K p))

def root : Root K (N^192) :=
  ⟨D.Labels,Point p,D.schedule,(parts p).rows,fun _ => inferInstance,
    (parts p).small,diagonal hN l⟩

variable (bias : Bias A) (h : Nat)

theorem padded (v : Fin h × Sigma (Point p) → K) (j : Fin (h+1)) (s : Sigma (Point p)) :
    let r := root hN l
    let x := Wire.eval (Wire.pads h [r.factor]) (fun z => v z.1)
    let y := Program.run (blocks bias h [r]) x
    Layer.run (parallel (h+1) (corrections hN l)) y ((j,s),()) =
      if hj : j.val < h then original l (fun t => v (⟨j.val,hj⟩,t)) s else 0 := by
  dsimp only
  erw [follow_pad bias h (root hN l) (corrections hN l) v j s]
  split
  · exact congrFun (evaluate hN l _) s
  · rfl

theorem cost :
    (Program.steps (blocks bias h [root hN l])).length +
      (parallel (h+1) (corrections hN l)).length = 8 + l.length := by
  rw [WindowShear.blocks_depth,parallel_length,depth]
  rfl

end Split

namespace Sequence
variable {roots : List (Root K P)}
    {R : coords (factors roots) → coords (factors roots) → Prop}
    {l : List (Action K (coords (factors roots)))}
    (d : Sequence P Q R [] l) (bias : Bias A) (h : Nat)

theorem padded (diag : compose (l.map Action.diag) = tensor (factors roots))
    (v : Vec K (Cells h roots)) :
    let f := factors roots
    let x := Wire.eval (Wire.pads h f) v
    let y := Layer.run (lift (h+1) roots d.program) (Program.run (blocks bias h roots) x)
    (∀ j, readCopy (h+1) f (widen h (digits f) j) y =
      compose (l.map Action.full) (readCopy h f j v)) ∧
    (∀ j, spare h (digits f) j → readCopy (h+1) f j y = (fun _ => 0)) := by
  obtain ⟨live,unused⟩ := lift_follow_pad bias h roots d.program v
  refine ⟨fun j => ?_,unused⟩
  exact (live j).trans (by rw [← diag]; exact d.run _)

theorem cost :
    (Program.steps (blocks bias h roots)).length + (lift (h+1) roots d.program).length =
      6*roots.length + 2 + l.length := by
  rw [WindowShear.blocks_depth,lift_length,d.size]

theorem lifted_edges (f : Step K (Cells (h+1) roots) (Q*P))
    (hf : f ∈ lift (h+1) roots d.program) (s : Cells (h+1) roots) :
    (f s).main.1 = s ∧ ∀ e ∈ (f s).extra,
      (unpack (h+1) (factors roots) e.1).1 = (unpack (h+1) (factors roots) s).1 ∧
      R (unpack (h+1) (factors roots) s).2 (unpack (h+1) (factors roots) e.1).2 :=
  lift_edges (h+1) roots d.program R (fun g hg i => congrArg Prod.fst (d.edges g hg i).1)
    (fun g hg i => (d.edges g hg i).2) f hf s

end Sequence
end ThinMatmul.Window
