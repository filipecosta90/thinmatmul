import ThinMatmul.WindowCursorOther
import ThinMatmul.WindowSlice

/-!
# A split selected by a word of labels

The selection may depend on labels at other roots. The data acted on
are the single line through the requested output with those other
coordinates held fixed. The diagonal has a concrete one-root
factorization, regardless of the selection policy.
-/
namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind WindowShear SpareCopies
universe u
variable {K : Type u} [CommRing K] {N : Nat} {a b : Reader K N} {l : List (Reader K N)}

abbrev Fiber (l : List (Reader K N)) (q : Word l) :=
  {z : Space l // coordLabels (roots l) z = q}

namespace Cursor
variable (i : Cursor a l) (d : Word l → Split a)
local instance (a : Reader K N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq


def action : Window.Action K (Space l) where
  diag v z := (Window.onParts (d (coordLabels (roots l) z)).diag).f (v ∘ i.put z) (i.read z)
  full v z := (d (coordLabels (roots l) z)).map (v ∘ i.put z) (i.read z)

def matrices (q : Word l) : Matrices (roots l) := i.site.choice (d q).diag

theorem diagonal : (i.action d).diag = varyTensor (roots l) (i.matrices d) := by
  refine Eq.trans ?_ (i.site.factor (fun q => (d q).diag))
  funext v z
  induction i with
  | here => rfl
  | @later l b i ih =>
    exact ih (fun q => d (z.1.1,q)) (fun t => v (z.1,t)) z.2

def change {q : Word l} (s : Fiber l q) (r : a.root.I (i.read s.val).1) : Fiber l q :=
  ⟨i.put s.val ⟨(i.read s.val).1,r⟩, by
    rw [i.put_label]
    change i.replace _ (i.read s.val).1 = _
    rw [i.read_label,i.replace_label,s.property]⟩

/-- The previous action on a different root operates on the fixed
fiber. It has no access to the new digit at the current root. -/
def other (q : Word l) : Op K (Fiber l q) :=
  fun v z => ((d q).diag (i.read z.val).1).f (v ∘ i.change z) (i.read z.val).2

theorem other_linear (q : Word l) : Linear (i.other d q) := by
  constructor
  · intro v w
    funext z
    exact congrFun (((d q).diag (i.read z.val).1).lf.add (v ∘ i.change z)
      (w ∘ i.change z)) (i.read z.val).2
  · intro c v
    funext z
    exact congrFun (((d q).diag (i.read z.val).1).lf.mul c
      (v ∘ i.change z)) (i.read z.val).2

/-- Replacing the active root does not affect a previous update at a
different occurrence when its selector is unchanged. -/
theorem other_action (j : Cursor b l) (ne : j.index ≠ i.index) (q : Word l)
    (v : Vec K (Space l)) (z : Fiber l q) (x : Local b)
    (fixed : d (j.replace q x.1) = d q) :
    (i.action d).diag v (j.put z.val x) =
      i.other d q (fun y => v (j.put y.val x)) z := by
  change (Window.onParts (d (coordLabels (roots l) (j.put z.val x))).diag).f
    (v ∘ i.put (j.put z.val x)) (i.read (j.put z.val x)) = _
  rw [j.put_label,z.property,fixed,j.read_put_other i ne]
  have eq : (v ∘ i.put (j.put z.val x)) = (fun t => v (j.put (i.put z.val t) x)) :=
    funext fun t => congrArg v (j.commute i ne z.val x t)
  rw [eq]
  rfl

end Cursor
end ThinMatmul.BlockVariance.Reader
