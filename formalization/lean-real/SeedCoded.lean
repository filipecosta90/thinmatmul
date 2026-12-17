import SeedCodes
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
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

open scoped Classical
namespace Row
variable (R : Row hm W G f B j (p::ps) c b)
    {ht : b = p.2.base+p.1.length} {pos : (strip ps).length = p.2.start}
    (g : p.2.Assignment (R.boundary ht pos))

open ReaderPolicy.Shared (ranks)
variable (D : R.BatchStep ht)

theorem alignedCode (hp : p ∈ o.seq) (ord : (p::ps).Pairwise Before)
    (w : Selected 0 j) (hI : 0 < I) (v : History ((D.turn (R.child w)).next.jobs.map Job.batch))
    (y : First I W G) (r : First I u.kept F → E m)
    (sim : (D.turn (R.child w)).next.flow.Simulates I v y.val
      (address (moved D (R.child w)).put) (scalar hm r)) :
    Aligned ((R.action g).run m hI) ((R.node (R.key w)).ticket (R.head w)).got r := by
  intro x b nz
  let T := D.turn (R.child w)
  let e := D.expose (R.child w)
  obtain ⟨a,eqa⟩ := occupied (N:=T.next) (moved D (R.child w)).put sim nz
  rw [← Live.at_put,← eqa]
  let d := outlet T e I a
  let s := R.outside g (R.key w)
  have put : (moved D (R.child w)).put a = (R.action g).axis.chart.run (s d.1,d.2) :=
    (g.entry ⟨R.key w,d.1⟩ d.2).symm
  rw [put,Pass.run, Cut.read]
  have hit := (R.action g).axis.label (s d.1) d.2
  rw [hit,Equiv.symm_apply_apply,Cut.check,Function.comp_apply]
  have cod := R.response_at g hp ord w d.1
  change (R.action g).code (p.2.past (s d.1).1) = _ at cod
  rw [cod]
  exact ((R.node (R.key w)).ticket (R.head w)).read_closeWindow I m
    (R.node (R.key w)).row T.out T.path.sweep e
    ((R.node (R.key w)).fresh (List.cons_ne_nil _ _)) T.next.size a

theorem extend (hI : 0 < I) (sched : Schedule (First I u.kept F))
    (hp : p ∈ o.seq) (ord : (p::ps).Pairwise Before)
    (a : Actions f) (hit : a p = R.action g)
    (put : Selected 0 j → First I W G ↪ First I u.kept F)
    (done : (next D ord pos).Done hI a put) : R.Done hI a put := by
  intro w y
  obtain ⟨fits,v,hv,sim⟩ := done w y
  let T := D.turn (R.child w)
  let e := D.expose (R.child w)
  let x := output m hI ps a (put w y)
  have h : T.next.flow.Simulates I v y.val (address (moved D (R.child w)).put)
      (scalar hm x) := sim
  have good := R.alignedCode g D hp ord w hI v y x h
  have on : ∀ i j, (R.action g).axis.chart.run (R.outside g (R.key w) i,j) =
      enter ht (R.atRow (R.key w)) (i,j) := fun i j => g.entry ⟨R.key w,i⟩ j
  obtain ⟨t,tv,u⟩ := D.pass (R.child w) hI (R.action g) (R.outside g (R.key w))
    on (R.response_at g hp ord w) sched y v (scalar hm x) h
  refine ⟨fits,t,?_,?_⟩
  · change ranks t = ranks (R.head w) ++ ranks v at tv
    change ranks v = ranks (R.tail w) at hv
    refine tv.trans ((congrArg (ranks (R.head w) ++ ·) hv).trans ?_)
    exact (ranks_cut (l:=(cfg n z).batches (ticks p) c)
      (r:=batches (cfg n z) ps (ClockPlan.finish (cfg n z) c (ticks p))) (R.data w)).symm
  · rw [output_step,hit,← compiled hm _ _ sched (uniform p (R.action g) m hI) x good]
    exact u

def Spot {ps : List (Piece u F)} (t : Row hm W G f B j ps c b)
    (put : Selected 0 j → First I W G ↪ First I u.kept F) :=
  ∀ w y, ∃ x, (t.atRow (t.key w)).put x = put w y

def Chosen (B : Book z o) (ps : List (Piece u F)) (a : Actions f)
    (put : Selected 0 j → First I W G ↪ First I u.kept F) :=
  ∀ p ∈ ps, ∀ w y, (a p).code (Log.prev p (f.symm (put w y)).1) = (B.ticket p w).code

theorem inheritSpot (ord : (p::ps).Pairwise Before)
    {put : Selected 0 j → First I W G ↪ First I u.kept F}
    (valid : (next D ord pos).Spot put) : R.Spot put := by
  intro w y
  obtain ⟨x,e⟩ := valid w y
  exact ⟨_,e⟩

include g in
theorem inheritCode (hp : p ∈ o.seq) (ord : (p::ps).Pairwise Before)
    (a : Actions f) (hit : a p = R.action g)
    {put : Selected 0 j → First I W G ↪ First I u.kept F}
    (valid : (next D ord pos).Spot put)
    (issued : Chosen B ps a put) : Chosen B (p::ps) a put := by
  intro r hr w y
  rcases List.mem_cons.mp hr with rfl | h
  case inr => exact issued _ h w y
  obtain ⟨x,e⟩ := valid w y
  let cut := outlet (D.turn (R.child w)) (D.expose (R.child w)) I x
  let h := R.outside g (R.key w)
  have eq : put w y = (R.action g).axis.chart.run (h cut.1,cut.2) :=
    e.symm.trans (g.entry ⟨R.key w,cut.1⟩ cut.2).symm
  rw [hit,eq,Log.prev,(R.action g).axis.label,← (R.action g).eq,Equiv.symm_apply_apply,
    R.active w]
  exact R.response_at g hp ord w cut.1
end Row
end Front
end ThinMatmul.LiveChart
