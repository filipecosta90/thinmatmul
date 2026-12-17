import SeedFinish
import SeedCoded
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400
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

def pieceEq : DecidableEq (Piece u F) :=
  letI : ∀ l, DecidableEq (Cut u F l) := by
    intro l x y
    cases x
    cases y
    simp only [Cut.mk.injEq]
    infer_instance
  inferInstanceAs (DecidableEq (Sigma fun l => Cut u F l))

namespace Row

structure Engine (hm : 0 < m) (W : Dots) (G : Shapes s) (f : Layout u I F) (B : Book z o) where
  progress : ∀ {p : Piece u F} {ps c b j} (R : Row hm W G f B j (p::ps) c b)
    (ht : b = p.2.base+p.1.length), R.BatchStep ht
  boundary : ∀ {p : Piece u F} {ps c b j} (R : Row hm W G f B j (p::ps) c b)
    (ht : b = p.2.base+p.1.length) (pos : (strip ps).length = p.2.start),
      Schedule R.A → p.2.Assignment (R.boundary ht pos)
  move : ∀ {p : Piece u F} {ps c b j} (R : Row hm W G f B j (p::ps) c b)
    {ht : b = p.2.base+p.1.length} (D : R.BatchStep ht)
    (ord : (p::ps).Pairwise Before) (pos : (strip ps).length = p.2.start),
    {t : Row hm W G f B j ps (ClockPlan.finish (cfg n z) c (ticks p)) p.2.base //
      t = next D ord pos}
  blank : RunClock.State s B.c → Actions f

structure Output (R : Row hm W G f B j ps c b) (hI : 0 < I) where
  a : Actions f
  put : Selected 0 j → First I W G ↪ First I u.kept F
  chosen : Chosen B ps a put
  done : R.Done hI a put
  spot : R.Spot put

def loop (Z : Engine hm W G f B) (hI : 0 < I) (sched : Schedule (First I u.kept F))
    {ps : List (Piece u F)} {c : Counts} {b : ℕ} (R : Row hm W G f B j ps c b) (sa : Schedule R.A)
    (ht : Heights lo b ps) (ord : ps.Pairwise Before)
    (mem : ∀ p ∈ ps, p ∈ o.seq) (bounds : Within ps (strip ps).length) : Output R hI := by
  match ps with
  | [] =>
    let a := Z.blank B.state
    let done := finishing R hI a
    exact ⟨a,done.val,by intro p h; contradiction,done.property.1,done.property.2⟩
  | p::ps =>
    let _ : DecidableEq (Piece u F) := pieceEq
    have pos := position ord bounds rfl
    let D := Z.progress R ht.1
    let g := Z.boundary R ht.1 pos sa
    let child := Z.move R D ord pos
    let rows : Schedule child.val.A := cast
      (congrArg (fun t => Schedule t.A) child.property.symm)
      (show Schedule (next D ord pos).A from R.kids sa)
    have sub : Within ps (strip ps).length := by rw [pos]; exact earlier_than ord
    let ans := loop Z hI sched child.val rows ht.2 (List.pairwise_cons.mp ord).2
      (fun _ h => mem _ (List.mem_cons_of_mem _ h)) sub
    let act := Function.update ans.a p (R.action g)
    have hit : act p = R.action g := Function.update_self ..
    have old (r : Piece u F) (hr : r ∈ ps) : act r = ans.a r := Function.update_of_ne (by
      rintro rfl
      exact Nat.lt_irrefl _ ((List.pairwise_cons.mp ord).1 r hr).2) _ _
    have spot : (next D ord pos).Spot ans.put := by
      exact Eq.mp (congrArg (fun t => Spot t ans.put) child.property) ans.spot
    have done : (next D ord pos).Done hI act ans.put := by
      refine (replace _ hI (fun r hr => (old r hr).symm) ?_)
      exact Eq.mp (congrArg (fun t => Done t hI ans.a ans.put) child.property) ans.done
    refine ⟨act,ans.put,?_,R.extend g D hI sched (mem _ List.mem_cons_self) ord act hit ans.put done,
      R.inheritSpot D ord spot⟩
    refine R.inheritCode g D (mem _ List.mem_cons_self) ord act hit spot ?_
    intro r hr w y
    rw [old r hr]
    exact ans.chosen r hr w y
end Row
end Front
end ThinMatmul.LiveChart
