import Adaptive
import LivePorts
import LiveEntry
import LiveTerminal

/-! A path through a single window must use the same addresses at
its ends as the two boundary embeddings. The condition compares
each step before they are regrouped into one reset. -/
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

open LiveCap.Inventory (Waiting Exposed)
variable {f : Layout u I F}
namespace Front
variable {N : Front hm z W G (p::ps) c b}
    {w : History ((cfg n z).batches (ticks p) c)}
    (ht : b = p.2.base+p.1.length) (T : N.Turn w)


def Passes (ht : b = p.2.base+p.1.length) (T : N.Turn w) (e : Exits T)
    (B : Position f N) (hI : 0 < I) (a : p.2.Pass f)
    (o : N.Outside I ↪ p.2.Other I) : Prop :=
  (∀ i x, a.axis.chart.run (o i,x) = Position.enter ht B (i,x)) →
  (∀ i, a.issued (o i) = (N.ticket w).code) →
  ∀ (sched : Schedule (First I u.kept F))
    (y : First I W G) (v : History (T.next.jobs.map Job.batch))
    (r : First I u.kept F → K hm),
    T.next.flow.Simulates I v y.val (address (Position.advance ht B T e).put) r →
      ∃ t, ReaderPolicy.Shared.ranks t = ReaderPolicy.Shared.ranks w ++ ReaderPolicy.Shared.ranks v ∧
        N.flow.Simulates I t y.val (address B.put)
          (Window.compose ((List.range (stamps n p.1).length).map
            (operator hm (a.run m hI) (N.ticket w).got sched)) r)

def Crossing : Prop :=
  ∀ {n d s m b : ℕ} {hm : 0 < m} {V W : Dots} {jobs : List Job} {F G : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {c : Counts} {p : Piece u F}
    {ps : List (Piece u F)} {N : Front hm z W G (p::ps) c b}
    {w : History ((cfg n z).batches (ticks p) c)}
    (ht : b = p.2.base+p.1.length) (T : N.Turn w),
    ∃ e : Exits T, ∀ {I} {f : Layout u I F} (B : Position f N) (hI : 0 < I)
      (a : p.2.Pass f) (o : N.Outside I ↪ p.2.Other I), Passes ht T e B hI a o

end Front
end
end ThinMatmul.LiveChart
