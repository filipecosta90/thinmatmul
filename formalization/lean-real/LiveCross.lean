import Adaptive
import LiveWalk
import LiveClosed
import LiveArrange

/-! The path through one window starts at the chart of its incoming
rows and ends exactly at the chosen returned rows. -/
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

theorem inlet_put (ht : b = p.2.base+p.1.length) (B : Position f N) :
    (N.inlet ht I).toEmbedding.trans (Position.enter ht B) = B.put := by
  apply Function.Embedding.ext
  intro x
  exact congrArg B.put ((N.inlet ht I).symm_apply_apply x)

set_option maxHeartbeats 1000000 in
theorem pass_window (ht : b = p.2.base+p.1.length) (T : N.Turn w)
    (one : (N.ticket w).One hm N.row)
    (start : ∀ I, (N.ticket w).Spots (LiveCap.Inventory.Inside.initial z N.row)
      m 0 (N.inlet ht I).toEmbedding)
    (finish : ∀ (d : LiveCap.Inventory.Inside z N.row [] T.out)
      (ok : (N.ticket w).InPlace d (stamps n p.1).length T.next.src) (I : ℕ),
      (N.ticket w).Spots d m (stamps n p.1).length (outlet T ((N.ticket w).closed d ok) I)) :
    ∃ e : Exits T, ∀ {I} {f : Layout u I F} (B : Position f N) (hI : 0 < I)
      (a : p.2.Pass f) (o : N.Outside I ↪ p.2.Other I), Passes ht T e B hI a o := by
  let J := N.ticket w
  have avail : J.SpotsExist m N.row := fun {_ _ _ _} => J.arranged m N.row
  have begin := J.initial_position N.row (N.fresh (List.cons_ne_nil _ _))
    (fun i => (N.size i).trans (show 2^b = 2^(p.2.base+p.1.length) by rw [ht]))
  obtain ⟨d,ok,run⟩ := J.walk one avail T.path _ begin J.begin_tick
  let e := J.closed d ok
  refine ⟨e,?_⟩
  intro I f B hI a o chart issued sched y v r sim
  have eq := run a hI o (Position.enter ht B) chart issued sched
    (N.inlet ht I).toEmbedding (outlet T e I) (start I) (finish d ok I) y v r sim
  erw [inlet_put ht B,← List.range_eq_range'] at eq
  exact eq

end Front
end
end ThinMatmul.LiveChart
