import LiveFast
import LiveStart
import SeedUpdates
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6100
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

attribute [local csimp] ChainRows.Runtime.updates
variable (hm : 0 < m) (mark : LiveCap.Marked (cfg n z) u.chunk q)
    (B : Book z o) (auth : Auth z o B q) {hi : ℕ}
    (size : ∀ i, (F i).x = 2^hi) {x : Pools}
    (pos : 0 < n^50) (ok : Pooled jobs (n^50) V x)
open LiveCap.Inventory (select provision)

include pos ok in
def start : {v : Front hm z (returned jobs (n^50) V) G o.seq.reverse B.c hi //
    v = begin hm mark B auth size} := by
  let dst := LiveCap.Inventory.select hm u.hn z q pos ok
  have eq := begin_chosen hm mark B auth size pos ok
  have full : dst.isSome := by unfold dst; rw [eq]; rfl
  let got := dst.get full
  have eg : got = (⟨u.kept,u.fits,(begin hm mark B auth size).flow⟩ :
      Flow.Crop (K hm) s (returned jobs (n^50) V) q V) :=
    Option.some.inj ((Option.some_get full).trans eq)
  have size' : got.D = u.kept := congrArg Flow.Crop.D eg
  let ret : Flow (K hm) s (returned jobs (n^50) V) q u.kept := size' ▸ got.f
  have good : ret = (begin hm mark B auth size).flow := by
    have aux (a b : Flow.Crop (K hm) s (returned jobs (n^50) V) q V)
        (same : a = b) : (congrArg Flow.Crop.D same ▸ a.f : Flow (K hm) s _ q b.D) = b.f := by
      subst b; rfl
    exact aux _ _ eg
  let row := changeList (list_flat o) (provision s n u.chunk V (card_windows o))
  have live : Mapped (cfg n z) ((pages o.seq.reverse).headD []) (pages o.seq.reverse).tail row ret :=
    good.symm ▸ (begin hm mark B auth size).live
  refine ⟨⟨B.state,u.kept,jobs,F,q,ret,row,size,(begin hm mark B auth size).fresh,live,auth⟩,?_⟩
  generalize ret = r at good live ⊢
  subst r
  rfl

include pos ok in
def first (I : ℕ) (j : History (jobs.map Job.batch)) :
    {r : Row hm (returned jobs (n^50) V) G (layout o I z) B j o.seq.reverse B.c hi //
      r = startRow hm mark B auth size I j} := by
  let v := start hm mark B auth size pos ok
  let make (v : {x : Front hm z (returned jobs (n^50) V) G o.seq.reverse B.c hi //
         x = begin hm mark B auth size}) : Row hm (returned jobs (n^50) V) G (layout o I z) B j o.seq.reverse B.c hi :=
    { A := Unit
      node := fun _ => v.val
      atRow := fun _ => v.property.symm ▸ begin_position hm mark B auth size I
      sep := fun _ _ _ _ _ => rfl
      key := fun _ => ()
      data := fun w => Book.convert B.batches_eq w.val
      same := fun w v => Book.fixed _ (Book.fixed_both w.property v.property)
      tickets := by intro w p h; rw [v.property]; rfl
      prior := by intro w y p hp miss; exact (miss (List.mem_reverse.mpr hp)).elim }
  refine ⟨make v,?_⟩
  have eq : v = ⟨_,rfl⟩ := Subtype.ext v.property
  rw [eq]
  rfl

end Front
end ThinMatmul.LiveChart
