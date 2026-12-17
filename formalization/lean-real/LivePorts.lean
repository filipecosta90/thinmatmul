import Adaptive
import LiveFront
import ChainRouteDistinct

/-! A boundary row stores the unread digits in the two current
registers. Past digits depend only on the two passive coordinates.
The same property holds at the next window. -/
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

structure Position (f : Layout u I F) (a : Front hm z W G ps c b) where
  put : a.Rows I ↪ First I u.kept F
  old : (a.row 2).P → (a.row 1).P → List Entry
  law : ∀ y, serial u.word (f.symm (put y)).1 =
    serial _ (spool ps (selected z a.row y)) ++
      old (((a.row 2).addr.symm y.val.2.1).1) (((a.row 1).addr.symm y.val.2.2.1).1)

abbrev Outside (N : Front hm z W G (p::ps) c b) (I : ℕ) :=
  Waiting I (rs:=stamps n p.1) (ts:=flat ps) N.row

def inlet (N : Front hm z W G (p::ps) c b) (ht : b = p.2.base+p.1.length) (I : ℕ) :
    N.Rows I ≃ N.Outside I × p.2.Local :=
  p.2.openWindow I z N.row (N.fresh (List.cons_ne_nil _ _)) (fun i => (N.size i).trans (by rw [ht]))

abbrev Exits (T : N.Turn w) :=
  Exposed z N.row (stamps n p.1) (N.ticket w).reader w T.out

def outlet (T : N.Turn w) (e : Exits T) (I : ℕ) :
    T.next.Rows I ↪ N.Outside I × p.2.Local :=
  (N.ticket w).closeWindow I m N.row T.out T.path.sweep e
    (N.fresh (List.cons_ne_nil _ _)) T.next.size

def tile (x : p.2.Local) := serial _ (p.2.localOrder (box (D u p.1) p.2.ps x).1)

namespace Position
variable (B : Position f N)

def enter (ht : b = p.2.base+p.1.length) (B : Position f N) :=
  (N.inlet ht I).symm.toEmbedding.trans B.put

theorem entered (ht : b = p.2.base+p.1.length) (B : Position f N)
    (a : N.Outside I) (x : p.2.Local) :
    serial u.word (f.symm (enter ht B (a,x))).1 =
      serial _ (spool ps (future z (x:=N.row) a)) ++ tile (p:=p) x ++
      B.old a.2.1.1 a.2.2.1.1 := by
  let y := (N.inlet ht I).symm (a,x)
  have step := p.2.peel_closed I z N.row (N.fresh (List.cons_ne_nil _ _))
    (fun i => (N.size i).trans (show 2^b = 2^(p.2.base+p.1.length) by rw [ht])) a x
  have passive := congrArg Prod.fst ((N.inlet ht I).apply_symm_apply (a,x))
  have l : ((N.row 2).addr.symm y.val.2.1).1 = a.2.1.1 :=
    congrArg (fun v : N.Outside I => v.2.1.1) passive
  have r : ((N.row 1).addr.symm y.val.2.2.1).1 = a.2.2.1.1 :=
    congrArg (fun v : N.Outside I => v.2.2.1.1) passive
  change peel s (flat ps) (stamps n p.1) (selected z N.row y) = _ at step
  change serial u.word (f.symm (B.put y)).1 = _
  rw [B.law,spool_cons,l,r]
  erw [step,Equiv.apply_symm_apply]
  rfl

def advance (ht : b = p.2.base+p.1.length) (B : Position f N)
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

end Position
end Front
end
end ThinMatmul.LiveChart
