import Adaptive
import LivePorts
import LiveAssign

/-! In a fixed incoming record, varying the current local coordinate
changes only the current window. This holds across all preceding
choices, including different virtual widths. -/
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

namespace Position
variable (B : Position f N) (pos : (strip ps).length = p.2.start)
  (a : N.Outside I) (x : p.2.Local)

theorem project (ht : b = p.2.base+p.1.length) (B : Position f N)
    (pos : (strip ps).length = p.2.start) (a : N.Outside I) (x : p.2.Local) :
    let y := p.2.join.symm (f.symm (enter ht B (a,x))).1
    serial _ (p.2.joint.out y.1).1 = serial _ (spool ps (future z (x:=N.row) a)) ∧
      y.2 = (box (D u p.1) p.2.ps x).1 ∧ p.2.past y.1 = B.old a.2.1.1 a.2.2.1.1 := by
  let y := p.2.join.symm (f.symm (enter ht B (a,x))).1
  have eq := p.2.serial_join y.1 y.2
  rw [Prod.mk.eta,show p.2.join y = _ from p.2.join.apply_symm_apply _,entered] at eq
  obtain ⟨l,r⟩ := List.append_inj eq.symm (by
    unfold tile
    rw [List.length_append,List.length_append,serial_size,serial_size,serial_size,serial_size,pos]
    rfl)
  obtain ⟨a₁,a₂⟩ := List.append_inj l (by rw [serial_size,serial_size,pos];rfl)
  exact ⟨a₁,p.2.localOrder.injective (serial_inj _ a₂),r⟩

def spectator (ht : b = p.2.base+p.1.length) (B : Position f N) (a : N.Outside I) :=
  (p.2.join.symm (f.symm (enter ht B (a,p.2.inhabited.some))).1).1

theorem spectator_word (ht : b = p.2.base+p.1.length) (B : Position f N)
    (pos : (strip ps).length = p.2.start) (a : N.Outside I) (x : p.2.Local) :
    (f.symm (enter ht B (a,x))).1 = p.2.join
      (spectator ht B a,(box (D u p.1) p.2.ps x).1) := by
  apply p.2.join.symm.injective
  rw [Equiv.symm_apply_apply]
  have h := project ht B pos a x
  have j := project ht B pos a p.2.inhabited.some
  exact Prod.ext (p.2.joint.out.injective (Prod.ext (serial_inj _ (h.1.trans j.1.symm))
      (serial_inj _ (h.2.2.trans j.2.2.symm)))) h.2.1

theorem advanced (ht : b = p.2.base+p.1.length) (B : Position f N)
    (pos : (strip ps).length = p.2.start) (T : N.Turn w) (e : Exits T) (y : T.next.Rows I) :
    p.2.join.symm (f.symm ((advance ht B T e).put y)).1 =
      (spectator ht B (outlet T e I y).1,(box (D u p.1) p.2.ps (outlet T e I y).2).1) := by
  change p.2.join.symm (f.symm (enter ht B ((outlet T e I y).1,(outlet T e I y).2))).1 = _
  rw [spectator_word ht B pos,Equiv.symm_apply_apply]

theorem accepted (ht : b = p.2.base+p.1.length) (B : Position f N)
    (pos : (strip ps).length = p.2.start) (T : N.Turn w) (e : Exits T) (y : T.next.Rows I) :
    (N.ticket w).Fits (p.2.join.symm (f.symm ((advance ht B T e).put y)).1).2 := by
  rw [advanced ht B pos]
  change (N.ticket w).Fits (box _ _ (outlet T e I y).2).1
  have eq := (N.ticket w).word_closeWindow I m N.row T.out T.path.sweep e
    (N.fresh (List.cons_ne_nil _ _)) T.next.size y
  unfold outlet
  erw [eq]
  exact (N.ticket w).fits_back I N.row T.out e y

end Position
end Front
end
end ThinMatmul.LiveChart
