import Adaptive
import LiveAligned
import LiveDone

/-! Apply one reset to the vector delivered by the rest of the block.
Use the proof of singleton entries only on the occupied rows. -/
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

namespace Row
variable (R : Row hm W G f B j (p::ps) c b)
    {ht : b = p.2.base+p.1.length} {pos : (strip ps).length = p.2.start}
    (g : p.2.Assignment (R.boundary ht pos))

open ReaderPolicy.Shared (ranks)
variable (D : R.BatchStep ht)

theorem prepend (hI : 0 < I) (sched : Schedule (First I u.kept F))
    (hp : p ∈ o.seq) (ord : (p::ps).Pairwise Before)
    (a : Actions f) (hit : a p = R.pass g)
    (put : Selected 0 j → First I W G ↪ First I u.kept F)
    (done : (next D ord pos).Done hI a put) : R.Done hI a put := by
  intro w y
  obtain ⟨fits,v,hv,sim⟩ := done w y
  let T := D.turn (R.child w)
  let e := D.expose (R.child w)
  let x := output m hI ps a (put w y)
  have h : T.next.flow.Simulates I v y.val (address (moved D (R.child w)).put)
      (scalar hm x) := sim
  have good := R.aligned g D hp ord w hI v y x h
  have on : ∀ i j, (R.pass g).axis.chart.run (R.outside g (R.key w) i,j) =
      enter ht (R.atRow (R.key w)) (i,j) := fun i j => g.entry ⟨R.key w,i⟩ j
  obtain ⟨t,tv,u⟩ := D.pass (R.child w) hI (R.pass g) (R.outside g (R.key w))
    on (R.code g hp ord w) sched y v (scalar hm x) h
  refine ⟨fits,t,?_,?_⟩
  · change ranks t = ranks (R.head w) ++ ranks v at tv
    change ranks v = ranks (R.tail w) at hv
    refine tv.trans ((congrArg (ranks (R.head w) ++ ·) hv).trans ?_)
    exact (ranks_cut (l:=(cfg n z).batches (ticks p) c)
      (r:=batches (cfg n z) ps (finish (cfg n z) c (ticks p))) (R.data w)).symm
  · rw [output_step,hit,← compiled hm _ _ sched (uniform p (R.pass g) m hI) x good]
    exact u

end Row
end Front
end
end ThinMatmul.LiveChart
