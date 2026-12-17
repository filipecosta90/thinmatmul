import SeedPolicy
import LiveStep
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
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I : ℕ} {X : Type} {xs : List X}
    {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ} (t : Cut u F ls)
attribute [local csimp] LiveCap.Computed.route_policy
def actions (m : ℕ) (key : Residues.Keys t.ps) (c : Code s) :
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

theorem actions_eq : @make = @actions := rfl
end ThinMatmul.LiveChart.Cut
