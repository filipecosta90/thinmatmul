import Adaptive
import LiveFlags
import ThinMatmul.RunClockWindow
import ChainRouteAxis

/-! Use the actual clock at one window. Its instructions may depend
on the digits outside this window. All residue keys see the same
instructions for the same outside word. -/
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
open ChainRows.Prefix.Machine.Live (Instructions applyProgram program)
open RunClock (Counts State)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {X : Type} {xs : List X}
    {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ} (t : Cut u F ls)

abbrev Local := Residues.Physical (D u ls).Labels t.ps
abbrev Other (I : ℕ) := Outside t.rest (t.free I)
abbrev SmallWord := Tuple (bundle (D u ls) t.ps)


structure Axis (f : Tuple u.word × Fin (u.passive I F) ≃ X) where
  pair : Tuple t.rest × t.SmallWord ≃ Tuple u.word
  score : ∀ x y, BlockVariance.center ℝ u.word (pair (x,y)) =
    BlockVariance.center ℝ t.rest x + BlockVariance.center ℝ (bundle (D u ls) t.ps) y
  chart : Iso (t.Other I × t.Local) X
  label : ∀ o i, (f.symm (chart.run (o,i))).1 = pair (o.1,(box (D u ls) t.ps i).1)

structure Code (s : ℕ) where
  z : Adaptive
  c : Counts
  state : State s c
  held : Held

def first (hI : 0 < I) : t.Other I :=
  let a := BlockVariance.tuples t.rest
  (a.entries.get ⟨0,LiveCap.tuple_pos _⟩,⟨0,t.free_pos hI⟩)

def make (m : ℕ) (key : Residues.Keys t.ps) (c : Code s) :
    Setup (Dual.make (E m) (level n) ls.reverse (by have := u.hn; omega)
      (DyadicBlock.radius (by have := u.hn; omega)) (Residues.shapes t.ps key)) where
  leg := 0
  batches := (Adaptive.cfg n c.z).batches (itinerary (level n) t.base ls.length) c.c
  policy := PackedLink.natural ((Adaptive.cfg n c.z).policy
    (itinerary (level n) t.base ls.length) c.state)
  held := c.held
  layout := clock _
  shift := RunClock.shift (itinerary (level n) t.base ls.length)
  other := Shared.change 0 (PackedLink.natural ((Adaptive.cfg n c.z).policy
    (itinerary (level n) t.base ls.length) c.state))
  entry := Dual.make_entry _ _ _ _ _ _

variable {f : Tuple u.word × Fin (u.passive I F) ≃ X}
    (a : t.Axis f) (hI : 0 < I) (c : Tuple t.rest → Code s)

def segment (m : ℕ) (a : t.Axis f) (hI : 0 < I) (c : Tuple t.rest → Code s) :
    Residues.Part (E m) n (level n) s (grade f) ls.reverse where
  hn := by have := u.hn; omega
  hr := DyadicBlock.radius (by have := u.hn; omega)
  ps := t.ps
  len := t.length
  Z := t.Other I
  z₀ := t.first hI
  zs := outSchedule _ _
  nd := outND _ _
  setup o k := t.make m k (c o.1)
  offset o := BlockVariance.center ℝ t.rest o.1
  e := a.chart
  score := LiveChart.score _ _ a.pair a.score f a.chart a.label

theorem exists_axis (f : Tuple u.word × Fin (u.passive I F) ≃ X) :
    Nonempty (t.Axis f) := by
  obtain ⟨p,h⟩ := t.split_exists
  exact ⟨⟨p,h,asIso (prepare (D u ls) t.ps p (t.exact_size I) f),
    prepare_label _ _ _ _ _⟩⟩

end
end ThinMatmul.LiveChart.Cut
