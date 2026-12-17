import MarkClose

/-! Compute the boundary permutations and the address carried into the next chart. -/
set_option autoImplicit false
set_option maxRecDepth 5600
set_option maxHeartbeats 1000000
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
section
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


attribute [local csimp] Cut.openWindow_eq grid_eq Ticket.eq_closeWindow Ticket.eq_reader
def run_inlet (N : Front hm z W G (p::ps) c b) (ht : b = p.2.base+p.1.length) (I : ℕ) :
    N.Rows I ≃ N.Outside I × p.2.Local :=
  p.2.openWindow I z N.row (N.fresh (List.cons_ne_nil _ _)) (fun i => (N.size i).trans (by rw [ht]))
theorem eq_inlet : @inlet = @run_inlet := rfl
attribute [local csimp] eq_inlet

def run_outlet (T : N.Turn w) (e : Exits T) (I : ℕ) :
    T.next.Rows I ↪ N.Outside I × p.2.Local :=
  (N.ticket w).closeWindow I m N.row T.out T.path.sweep e
    (N.fresh (List.cons_ne_nil _ _)) T.next.size
theorem eq_outlet : @outlet = @run_outlet := rfl
attribute [local csimp] eq_outlet

namespace Position
def run_enter (ht : b = p.2.base+p.1.length) (B : Position f N) :=
  (N.inlet ht I).symm.toEmbedding.trans B.put
theorem eq_enter : @enter = @run_enter := rfl
attribute [local csimp] eq_enter

def run_advance (ht : b = p.2.base+p.1.length) (B : Position f N)
    (T : N.Turn w) (e : Exits T) : Position f T.next where
  put := (outlet T e I).trans (enter ht B)
  old a b :=
    let v := e.pull 2 (T.prev 2 a)
    let y := e.pull 1 (T.prev 1 b)
    serial _ (p.2.localOrder (grid p (chooseDeck z s _ v.2 y.2))) ++ B.old v.1 y.1
  law y := by
    let d := outlet T e I y
    change serial _ (f.symm (enter ht B (d.1,d.2))).1 = _
    rw [entered,T.carry]
    dsimp only
    rw [T.prev_eq,T.prev_eq,← List.append_assoc]
    have g : (box (D u p.1) p.2.ps d.2).1 = grid p (e.back I T.next.src y).2.1 :=
      (N.ticket w).word_closeWindow I m N.row T.out T.path.sweep e
        (N.fresh (List.cons_ne_nil _ _)) T.next.size y
    rw [tile,g]
    rfl
theorem eq_advance : @advance = @run_advance := rfl
attribute [local csimp] eq_advance

end Position
end Front
end
end ThinMatmul.LiveChart
