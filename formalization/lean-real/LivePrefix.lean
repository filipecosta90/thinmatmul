import Adaptive
import LiveStep

/-! Window validity factors through just the reserved digits and
the clock state selected by the earlier windows. -/
namespace ThinMatmul.LiveChart.Cut
open PackedBranch (Job Dots Shapes)
open Population (ell)
open LiveCap (Site)
open ThinMatmul.Dyadic (level Pair)
open ReaderPolicy ReaderPolicy.DyadicBlock
open ReaderResidue (Iso)
open BlockVariance (Tuple)
open IntegralAlgebra
open VectorBranch (On)
open ChainRows.Prefix.Machine
open ChainRows.Prefix.Machine.Live (Instructions applyProgram program)
open RunClock (Counts State)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {X : Type} {xs : List X}
    {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ} (t : Cut u F ls)

def schedule (q : Code s) : Instructions :=
  (0,q.held,⟨(Adaptive.cfg n q.z).batches (itinerary (level n) t.base ls.length) q.c,
    PackedLink.natural ((Adaptive.cfg n q.z).policy
      (itinerary (level n) t.base ls.length) q.state)⟩)

variable {f : Tuple u.word × Fin (u.passive I F) ≃ On xs}
    (a : t.Axis f) (hI : 0 < I) (c : Tuple t.rest → Code s)

def check (c : Tuple t.rest → Code s) (x : Tuple t.rest × t.SmallWord) :=
  applyProgram (t.schedule (c x.1)) (raw (D u ls) t.ps x.2)

theorem put_label (m : ℕ) (o : t.Other I) (x : Residues.Keys t.ps)
    (y : BlockVariance.Reader.Space ((t.segment m a hI c).window.readers (o,x))) :
    let W := (t.segment m a hI c).window
    let i := (Residues.split (E m) (level n) ls.reverse
      (by have := u.hn; omega) (DyadicBlock.radius (by have := u.hn; omega)) t.ps).put x y
    a.pair.symm (f.symm (W.part.put (o,x) y)).1 = (o.1,(box (D u ls) t.ps i).1) := by
  exact (congrArg a.pair.symm (a.label o _)).trans (a.pair.symm_apply_apply _)

theorem read (m : ℕ) (i : On xs) :
    Live.read (t.segment m a hI c).window i =
      t.check c (a.pair.symm (f.symm i).1) := by
  let W := (t.segment m a hI c).window
  suffices e : ∀ x (y : BlockVariance.Reader.Space (W.readers x)),
      Live.read W (W.part.put x y) = t.check c (a.pair.symm (f.symm (W.part.put x y)).1) from
    W.part.right i ▸ e (W.part.get i).1 (W.part.get i).2
  intro x y
  obtain ⟨o,k⟩ := x
  refine (Live.at_put W (o,k) y).trans ?_
  have hit := t.put_label a hI c m o k y
  have eq := LiveChart.bits (ds:=ls.reverse) (E m) (n:=n)
    (show 2 ≤ n by have := u.hn; omega)
    (DyadicBlock.radius (by have := u.hn; omega)) t.ps k y
  erw [show a.pair.symm (f.symm (W.part.put (o,k) y)).1 = _ from hit]
  exact congrArg (applyProgram (t.schedule (c o.1))) eq

theorem unchanged (m : ℕ) (x : (t.segment m a hI c).window.X)
    (y z : BlockVariance.Reader.Space ((t.segment m a hI c).window.readers x)) :
    let W := (t.segment m a hI c).window
    (a.pair.symm (f.symm (W.part.put x y)).1).1 =
      (a.pair.symm (f.symm (W.part.put x z)).1).1 := by
  obtain ⟨o,k⟩ := x
  exact (congrArg Prod.fst (t.put_label a hI c m o k y)).trans
    (congrArg Prod.fst (t.put_label a hI c m o k z)).symm

end
end ThinMatmul.LiveChart.Cut
