import Adaptive
import LiveSegment
import LivePathSize
import LiveDeckSplit
import ChainRouteClose

/-! Data carried at a window boundary. The empty suffix needs no
fresh shared indices and consists only of the final permutation. -/
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open scoped Classical
noncomputable section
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
open LiveCap.Inventory (Board Mapped baseWidths)
variable {W : Dots} {b : ℕ}

def pages (ps : List (Piece u F)) := ps.map (fun p => stamps n p.1)

structure Front (hm : 0 < m) (z : Adaptive) (W : Dots) (G : Shapes s)
    (ps : List (Piece u F)) (c : Counts) (b : ℕ) where
  state : State s c
  dots : Dots
  jobs : List Job
  src : Shapes s
  plan : Plan s jobs src G
  flow : Flow (K hm) s W plan dots
  row : Board s n (ps.length-1) (flat ps) dots
  size : ∀ i, (src i).x = 2^b
  fresh : ps ≠ [] → ∀ i, (row i).w = baseWidths n s
  live : Mapped (cfg n z) ((pages ps).headD []) (pages ps).tail row flow
  policy : (⟨_,PackedLink.natural plan.policy⟩ : Policies) = clockAt (cfg n z) ps state

namespace Front
abbrev Rows (N : Front hm z W G ps c b) (I : ℕ) := First I N.dots N.src
def ticket (N : Front hm z W G (p::ps) c b)
    (w : History ((cfg n z).batches (ticks p) c)) : Ticket z p := ⟨c,N.state,w⟩

structure Turn (N : Front hm z W G (p::ps) c b)
    (w : History ((cfg n z).batches (ticks p) c)) where
  next : Front hm z W G ps (finish (cfg n z) c (ticks p)) p.2.base
  state : next.state = after (cfg n z) (ticks p) N.state w
  out : Board s n ps.length (flat ps) next.dots
  path : LiveCap.Inventory.Path z N.row N.flow (stamps n p.1) (N.ticket w).reader w out next.flow
  prev : ∀ i : Fin 3, (next.row i).P → (out i).P
  prev_eq : ∀ i (x : Fin (next.dots i)), prev i (((next.row i).addr.symm x).1) = ((out i).addr.symm x).1
  carry : ∀ (I : ℕ) (y : next.Rows I), selected z next.row y = selected z out y

end Front
end
end ThinMatmul.LiveChart
