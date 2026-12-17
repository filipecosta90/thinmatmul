import ThinMatmul.ReaderResidueParts
import ThinMatmul.SpareCopies

/-!
# Linear matrices acting on one part

An isomorphism with one linear direction automatically has a linear
inverse. Reindexing both ends of a part and adding arbitrary passive
indices preserve this property.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind
open ThinMatmul.SpareCopies (Linear plus scale)
universe u
variable {K : Type u} [CommRing K] {I J : Type}

namespace Iso
variable {A B : Type u}

def inverse (e : Iso A B) : Iso B A := ⟨e.undo,e.run,e.right,e.left⟩

theorem linear_undo {e : Iso (I → K) (J → K)} (lin : Linear e.run) : Linear e.undo := by
  constructor
  · intro x y
    have h := e.left (plus (e.undo x) (e.undo y))
    rw [lin.add,e.right,e.right] at h
    exact h
  · intro a x
    have h := e.left (scale a (e.undo x))
    rw [lin.mul,e.right] at h
    exact h

def matrix (e : Iso (I → K) (I → K)) (lin : Linear e.run) : SpareCopies.Iso K I :=
  ⟨e.run,e.undo,lin,linear_undo lin,e.right,e.left⟩

def matrixOfUndo (e : Iso (I → K) (I → K)) (lin : Linear e.undo) : SpareCopies.Iso K I :=
  ⟨e.run,e.undo,linear_undo (e := e.inverse) lin,lin,e.right,e.left⟩

def index (K : Type u) (e : Iso I J) : Iso (I → K) (J → K) where
  run x i := x (e.undo i)
  undo x i := x (e.run i)
  left x := funext fun i => congrArg x (e.left i)
  right x := funext fun i => congrArg x (e.right i)

theorem linear_index (e : Iso I J) : Linear (e.index K).run :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩
end Iso

def reindex (e : Iso I J) (A : SpareCopies.Iso K I) : SpareCopies.Iso K J where
  f := (e.index K).run ∘ A.f ∘ (e.inverse.index K).run
  g := (e.index K).run ∘ A.g ∘ (e.inverse.index K).run
  lf := e.linear_index.comp (A.lf.comp e.inverse.linear_index)
  lg := e.linear_index.comp (A.lg.comp e.inverse.linear_index)
  fg x := by
    change (e.index K).run (A.f ((e.index K).undo ((e.index K).run (A.g ((e.index K).undo x))))) = x
    rw [(e.index K).left,A.fg,(e.index K).right]
  gf x := by
    change (e.index K).run (A.g ((e.index K).undo ((e.index K).run (A.f ((e.index K).undo x))))) = x
    rw [(e.index K).left,A.gf,(e.index K).right]

def copies (J : Type) (A : SpareCopies.Iso K I) : SpareCopies.Iso K (J × I) where
  f x z := A.f (fun i => x (z.1,i)) z.2
  g x z := A.g (fun i => x (z.1,i)) z.2
  lf := ⟨fun x y => funext fun z => congrFun
    (A.lf.add (fun i => x (z.1,i)) (fun i => y (z.1,i))) z.2,
    fun a x => funext fun z => congrFun (A.lf.mul a (fun i => x (z.1,i))) z.2⟩
  lg := ⟨fun x y => funext fun z => congrFun
    (A.lg.add (fun i => x (z.1,i)) (fun i => y (z.1,i))) z.2,
    fun a x => funext fun z => congrFun (A.lg.mul a (fun i => x (z.1,i))) z.2⟩
  fg x := funext fun z => congrFun (A.fg (fun i => x (z.1,i))) z.2
  gf x := funext fun z => congrFun (A.gf (fun i => x (z.1,i))) z.2

end ThinMatmul.ReaderResidue
