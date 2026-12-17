import Adaptive
import LiveDone

/-! All selections begin on the same complete incoming rectangle. -/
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

open VectorBranch (Fixed fixed_cut)
open LiveCap.Inventory (Waiting Exposed)
open Front (Position Exits)
open Front.Position (enter advance entered spectator)
variable {f : Layout u I F} {B : Book z o} {j : History (jobs.map Job.batch)}
  {lo : ℕ}

namespace Front
variable {A : Type}

variable (hm : 0 < m) (mark : LiveCap.Marked (cfg n z) u.chunk q)
    (B : Book z o) (auth : Auth z o B q) {hi : ℕ}
    (size : ∀ i, (F i).x = 2^hi)

def startRow (I : ℕ) (j : History (jobs.map Job.batch)) :
    Row hm (returned jobs (n^50) V) G (layout o I z) B j o.seq.reverse B.c hi where
  A := Unit
  node _ := begin hm mark B auth size
  atRow _ := begin_position hm mark B auth size I
  sep _ _ _ _ _ := rfl
  key _ := ()
  data w := Book.convert B.batches_eq w.val
  same w v := Book.fixed _ (Book.fixed_both w.property v.property)
  tickets _ _ _ := rfl
  prior _ _ _ hp miss := (miss (List.mem_reverse.mpr hp)).elim

theorem initial_test (hI : 0 < I) (a : Actions (layout o I z))
    (put : Selected 0 j → End u I G ↪ First I u.kept F)
    (h : (startRow hm mark B auth size I j).Done hI a put)
    (w : Selected 0 j) (y : End u I G) :
    (begin hm mark B auth size).flow.Simulates I w.val y.val (onRow I u.kept F)
      (scalar hm (output m hI o.seq.reverse a (put w y))) := by
  obtain ⟨_,v,e,test⟩ := h w y
  have eq : v = w.val := ranks_inj (e.trans (ranks_convert B.batches_eq w.val))
  subst v
  have r : address (begin_position hm mark B auth size I).put = onRow I u.kept F := by
    funext x
    change (onRow I u.kept F x).map (fun t => t) = _
    simp
  rw [← r]
  exact test

end Front
end
end ThinMatmul.LiveChart
