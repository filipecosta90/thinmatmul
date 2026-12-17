import RouteRotate
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical

variable {j : Job} {L H : Dots} (z : Method K j)
  (α : Layout s j)
  (u : Fin j.batch.s → Nat) (room : Q*z.cost u ≤ L j.batch.held)

namespace Test
private theorem pose (α : Layout s j) (I : Nat) (L : Dots) (q : Nat)
    (f : MultiState.Block j.batch.s) :
    orient j.batch.held j.sw (α.split.config I (dotU j.batch j.sw L) q
      (dotW j.batch j.sw L) f α.rest) = config I (place j.batch L q) (α.axes f) :=
  placed j.batch j.sw I L q _

private theorem start (j : Job) (L : Dots) : place j.batch L (L j.batch.held) = L := by
  funext i
  unfold place
  split <;> simp_all

def sides (I Q : Nat) (L : Dots) (u : Fin j.batch.s → Nat)
    (room : Q*z.cost u ≤ L j.batch.held) :
    View K (config I L α.start)
      (fun h => config I (place j.batch L (Q*z.give α u h)) (α.next h)) := by
  let x := sheet z.split z.pos α.active u I (dotU j.batch j.sw L)
    (dotW j.batch j.sw L) room α.split α.rest
  have y := turn j.sw (G:=α.split.config I (dotU j.batch j.sw L) (L j.batch.held)
    (dotW j.batch j.sw L) (MultiState.parent j.batch.s j.a j.b j.r) α.rest)
    (d:=fun h => α.split.config I (dotU j.batch j.sw L) (Q*z.give α u h)
      (dotW j.batch j.sw L) (MultiState.child j.a j.b j.c (α.active.labels h)) α.rest) x
  simp only [pose,start] at y
  exact y

theorem sides_eq (I : Nat) :
    Correct (z.node α I L Q u room) (sides z α I Q L u room) := by
  let f := configurations z.split z.pos I (dotU j.batch j.sw L) Q (dotW j.batch j.sw L)
    α.active u room α.split α.rest
  let x := sheet z.split z.pos α.active u I (dotU j.batch j.sw L)
    (dotW j.batch j.sw L) room α.split α.rest
  have e := turn_eq f x j.sw (fun q => sheet_eq ..)
  apply transport e
  · simp only [pose,start]
    rfl
  · simp only [pose]
    rfl
  · unfold Method.node
    exact mp ..
  · unfold sides
    exact mp ..

variable (f : Frame K j L)

def focus (I : Nat) (α : Layout s j) :
    View K (config I f.entry α.start)
      (fun h => config I (f.leave α h) (α.next h)) := by
  have g := sides f.method α I f.Q f.entry f.widths (Nat.le_of_eq f.entry_eq.symm)
  simp only [f.leave_eq] at g
  exact g

theorem focus_eq (I : Nat) (α : Layout s j) :
    Correct (f.core I α) (focus f I α) := by
  apply transport (sides_eq f.method α f.widths (Nat.le_of_eq f.entry_eq.symm) I)
  · rfl
  · funext i
    rw [f.leave_eq]
  · unfold Frame.core
    exact mp ..
  · unfold focus
    exact mp ..

end Test
end
end ThinMatmul.PackedBranch.Parallel
