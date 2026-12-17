import ThinMatmul.WindowShearRoute
import ThinMatmul.WindowShearAxes

/-!
# Window matrices controlled by the complete label tuple

The matrix on a root may now depend on the held labels of *all*
roots, including their split digits. Each shear keeps the common
row layout and grades. Its actual row is selected by the entire
tuple, with no extra fan-in or stages.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Step Bias Full Program Wire)
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] {P Q : Nat}
    (bias : Bias A) (h : Nat) (l : List (Root K P)) (D : Labels l → Matrices l)
    (p : Nat) (dir : Bool)

def varyShear : Full K (Cells (h+1) l) A P where
  toBlock := { (shear bias h p 1 dir l).toBlock with
    steps := route (observe (h+1) l) l.length
      (fun x => (selected bias h p dir l (D x)).steps)
    main := by
      intro f hf z
      obtain ⟨g,hg,eq⟩ := route_row _ _ _ (fun x => selected_length bias h p dir l (D x)) f hf z
      rw [eq,← selected_grade bias h p dir l (D (observe (h+1) l z))]
      exact (selected _ _ _ _ _ _).main _ hg z
    rising := by
      intro f hf z e he
      obtain ⟨g,hg,eq⟩ := route_row _ _ _ (fun x => selected_length bias h p dir l (D x)) f hf z
      rw [eq] at he
      rw [← selected_grade bias h p dir l (D (observe (h+1) l z))]
      exact (selected _ _ _ _ _ _).rising _ hg z e he }
  covers := (shear bias h p 1 dir l).covers

theorem vary_steps : (varyShear bias h l D p dir).steps.length = l.length :=
  route_length _ _ _

theorem vary_fixed (f : Step K (Cells (h+1) l) P)
    (hf : f ∈ (varyShear bias h l D p dir).steps) : Fixed (observe (h+1) l) f :=
  route_fixed _ _ _ (fun x => selected_length bias h p dir l (D x))
    (fun x => selected_fixed bias h p dir l (D x)) f hf

theorem vary_agree (x : Labels l) {v w : Vec K (Cells (h+1) l)}
    (ok : Agree (observe (h+1) l) x v w) :
    Agree (observe (h+1) l) x ((varyShear bias h l D p dir).toBlock.run v)
      (selectedAxes (if dir then upperAxis h p 1 else lowerAxis h p 1) l (D x) w) := by
  rw [← selected_run bias]
  exact route_eval _ _ _ (fun y => selected_length bias h p dir l (D y))
    (fun y => selected_fixed bias h p dir l (D y)) x ok

def varyRound : Program K (Cells (h+1) l) A P :=
  [Wire.block bias (Wire.swaps h p (factors l)),
   (varyShear bias h l D p true).toBlock,
   (varyShear bias h l D p false).toBlock,
   (varyShear bias h l D p true).toBlock]

def varyBlocks : Program K (Cells (h+1) l) A P :=
  varyRound bias h l D 0 ++ varyRound bias h l D 1

theorem round_agree (x : Labels l) {v w : Vec K (Cells (h+1) l)}
    (ok : Agree (observe (h+1) l) x v w) :
    Agree (observe (h+1) l) x (Program.run (varyRound bias h l D p) v)
      (selectedRound h p l (D x) w) := by
  let wire := Wire.block (P:=P) bias (Wire.swaps h p (factors l))
  have wire_ok : Agree (observe (h+1) l) x (wire.run v) (wire.run w) :=
    ((swaps_fixed h l p).block bias (P:=P) _ List.mem_cons_self).agree ok
  have start : Agree (observe (h+1) l) x (wire.run v) (selectedAxes (swapAxis h p) l (D x) w) := by
    rw [← selected_swaps,← Wire.run_block (P:=P) bias]
    exact wire_ok
  simp only [varyRound,Program.run_cons]
  exact vary_agree bias h l D p true x
    (vary_agree bias h l D p false x (vary_agree bias h l D p true x start))

theorem vary_run (v : Vec K (Cells (h+1) l)) (z : Cells (h+1) l) :
    Program.run (varyBlocks bias h l D) v z =
      selectedLayers h l (D (observe (h+1) l z)) v z := by
  rw [varyBlocks,Program.run_append]
  have start : Agree (observe (h+1) l) (observe (h+1) l z) v v := fun _ _ => rfl
  exact round_agree bias h l D 1 _ (round_agree bias h l D 0 _ start) z rfl

theorem varyCopies (v : Vec K (Cells h l)) :
    let f := factors l
    let y := Program.run (varyBlocks bias h l D) (Wire.eval (Wire.pads h f) v)
    (∀ j, readCopy (h+1) f (widen h (digits f) j) y =
      varyTensor l D (readCopy h f j v)) ∧
    (∀ j, spare h (digits f) j → readCopy (h+1) f j y = (fun _ => 0)) := by
  dsimp only
  constructor
  · intro j
    funext z
    rw [readCopy,Function.comp_apply,vary_run,labels_at]
    exact congrFun ((selected_copies h l (D (coordLabels l z)) v).1 j) z
  · intro j hj
    funext z
    rw [readCopy,Function.comp_apply,vary_run,labels_at]
    exact congrFun ((selected_copies h l (D (coordLabels l z)) v).2 j hj) z

theorem varyFollowPad (fs : List (Step K (Coords l) Q)) (v : Vec K (Cells h l)) :
    let f := factors l
    let x := Wire.eval (Wire.pads h f) v
    let y := Layer.run (lift (h+1) l fs) (Program.run (varyBlocks bias h l D) x)
    (∀ j, readCopy (h+1) f (widen h (digits f) j) y =
      Layer.run fs (varyTensor l D (readCopy h f j v))) ∧
    (∀ j, spare h (digits f) j → readCopy (h+1) f j y = (fun _ => 0)) := by
  obtain ⟨live,unused⟩ := varyCopies bias h l D v
  dsimp only
  constructor
  · intro j
    rw [lift_run,live]
  · intro j hj
    rw [lift_run,unused j hj,run_zero]

end ThinMatmul.WindowShear
