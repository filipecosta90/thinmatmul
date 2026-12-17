import ProgressTurn
import MarkPorts

/-! Advance each child separately along its selected ranks and their
actual passive positions, preserving the schedule used by the traversal. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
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

namespace Row


variable (R : Row hm W G f B j (p::ps) c b)
def progress (ht : b = p.2.base+p.1.length) : R.BatchStep ht :=
  let run := fun a : R.Children => arrive (R.node a.1) a.2.val ht
  ⟨fun a => (run a).turn,fun a => (run a).exits,
    fun a hI k e => (run a).pass (R.atRow a.1) hI k e⟩

attribute [local csimp] Position.eq_advance

def move {ht : b = p.2.base+p.1.length} (D : R.BatchStep ht)
    (ord : (p::ps).Pairwise Before) (pos : (strip ps).length = p.2.start) :
    {t : Row hm W G f B j ps (finish (cfg n z) c (ticks p)) p.2.base //
      t = next D ord pos} :=
  ⟨{
        A := R.Children
        node := fun a => (D.turn a).next
        atRow := fun a => Position.advance ht (R.atRow a.1) (D.turn a) (D.expose a)
        key := fun w => (R.key w,⟨R.head w,w,rfl⟩)
        data := fun w => (separate p ps c z (R.data w)).2
        sep := (next D ord pos).sep
        same := (next D ord pos).same
        tickets := (next D ord pos).tickets
        prior := (next D ord pos).prior },rfl⟩

end Row
end Front
end ThinMatmul.LiveChart
