import SeedSchedules
import SeedEnd
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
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

def moveEq : DecidableEq Move := by
  intro x y
  cases x
  cases y
  simp only [BlockVariance.Move.mk.injEq]
  infer_instance

def entryEq : DecidableEq Entry :=
  letI : DecidableEq Move := moveEq
  inferInstanceAs (DecidableEq (Sigma fun m : Move => m.Slot))

namespace Row
variable (R : Row hm W G f B j (p::ps) c b)
    {ht : b = p.2.base+p.1.length} {pos : (strip ps).length = p.2.start}
    (g : p.2.Assignment (R.boundary ht pos))

abbrev User := Σ w : Selected 0 j, (R.node (R.key w)).Outside I

def usersAt : Schedule R.User :=
  enumPair (allFixed j) (fun w => fans (R.node (R.key w)) I)

attribute [local csimp] Cut.behind_eq

def stampsFor (a : R.User) :=
  p.2.past (R.outside g (R.key a.1) a.2).1

def response (a : R.User) : Code s :=
  ((R.node (R.key a.1)).ticket (R.head a.1)).code

def alphabet : List (List Entry × Code s) :=
  R.usersAt.entries.map (fun a => (R.stampsFor g a,R.response a))

def answer (target : List Entry) : Code s :=
  let _ := entryEq
  let here := R.alphabet g |>.find? fun b => decide (b.1 = target)
  (here.map Prod.snd).getD
    ⟨z,c,(R.node (R.key ⟨j,VectorBranch.fixed_of_numbers (by decide : 4 ≤ 4) j j rfl⟩)).state,
      decode 4 (fun _ => 0)⟩

def action : p.2.Pass f :=
  ⟨g.axis,g.order,R.answer g⟩

theorem response_eq (hp : p ∈ o.seq) (ord : (p::ps).Pairwise Before)
    (a : R.User) : B.issued j p (R.stampsFor g a) = R.response a :=
  R.code g hp ord a.1 a.2

theorem assigns (hp : p ∈ o.seq) (ord : (p::ps).Pairwise Before)
    (a : R.User) : R.answer g (R.stampsFor g a) = R.response a := by
  let _ := entryEq
  unfold answer
  cases hit : (R.alphabet g).find? (fun b => decide (b.1 = R.stampsFor g a)) with
  | none =>
    have miss := List.find?_eq_none.mp hit (R.stampsFor g a,R.response a)
      (List.mem_map.mpr ⟨a,R.usersAt.covers a,rfl⟩)
    exact False.elim (by simp at miss)
  | some v =>
    have h : v.1 = R.stampsFor g a := of_decide_eq_true
      (List.find?_some (p:=fun b : List Entry × Code s => decide (b.1 = R.stampsFor g a)) hit)
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
    exact (R.response_eq g hp ord x).symm.trans
      ((congrArg (B.issued j p) h).trans (R.response_eq g hp ord a))

theorem response_at (hp : p ∈ o.seq) (ord : (p::ps).Pairwise Before)
    (w : Selected 0 j) (i : (R.node (R.key w)).Outside I) :
    (R.action g).issued (R.outside g (R.key w) i) =
      ((R.node (R.key w)).ticket (R.head w)).code :=
  R.assigns g hp ord ⟨w,i⟩
end Row
end Front
end ThinMatmul.LiveChart
