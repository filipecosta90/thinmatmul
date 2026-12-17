import WindowOpen
import LiveInput
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

open Cut
open PackedHistory (Batch Rank Policy execute numbers empty)
open ThinMatmul.Dyadic (Pair level)
open RunClock (Counts State)
open ClockPlan (finish)
open Adaptive (cfg)
open ReaderPolicy.DyadicBlock (itinerary)
open BlockVariance (parts)
open Population (ell)
variable {z : Adaptive} {c : Counts} {a : RunClock.Config} {l : List Batch}
  {ps : List (Piece u F)} {p : Piece u F} {o : Cut.Order u F}
open LiveCap (Stamp steps)
open LiveCap.Inventory (Deck glyph stamps)
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
variable {es ts : List Stamp} {ls : List ℕ} {e : Stamp}

open PackedBranch.Parallel (Flow)
variable {W : Dots} {b : ℕ}

open VectorBranch (Fixed fixed_cut)
attribute [local csimp] combine_eq grid_eq

def unroll : (ps : List (Piece u F)) → Deck s (flat ps) ≃ Tuple (strip ps)
  | [] => Equiv.refl Unit
  | p::ps =>
    (peel s (flat ps) (stamps n p.1)).trans
      (((Equiv.prodComm _ _).trans ((unroll ps).prodCongr ((grid p).trans p.2.localOrder))).trans
        ((combine _ _).trans (castOrder (strip_cons p ps).symm).e))

theorem spool_eq : @spool = @unroll := by
  funext n d s V jobs F u ps
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [spool,unroll,ih]

attribute [local csimp] spool_eq
def stripCode (o : Cut.Order u F) : Deck s (stamps n u.chunk) ≃ Tuple u.word :=
  ((Equiv.cast (congrArg (Deck s) (list_flat o).symm)).trans
    (spool o.seq.reverse)).trans (castOrder (list_strip o)).e
theorem ribbon_eq : @ribbon = @stripCode := rfl
attribute [local csimp] ribbon_eq

def startAt (o : Cut.Order u F) (I : ℕ) (z : Adaptive) : Layout u I F :=
  (((bare u I F).trans (openingRows u I F z)).trans
    ((ribbon o).prodCongr (Equiv.refl _))).symm

theorem layout_eq : @layout = @startAt := rfl
end ThinMatmul.LiveChart
