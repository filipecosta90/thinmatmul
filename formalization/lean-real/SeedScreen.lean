import SeedRaster
import SeedLoop
import SeedChart
import SeedBoot
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6900
set_option cleanup.letToHave false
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

variable (hm : 0 < m) (mark : LiveCap.Marked (cfg n z) u.chunk q)
    (B : Book z o) (auth : Auth z o B q) {hi : ℕ}
    (size : ∀ i, (F i).x = 2^hi) {x : Pools}
    (pos : 0 < n^50) (ok : Pooled jobs (n^50) V x)

attribute [local csimp] layout_eq ChainRows.Runtime.updates LiveCap.Computed.Storage.returned_compiled
open scoped Classical

include pos ok in
def card (I : ℕ) (hI : 0 < I)
    (heights : Heights lo hi o.seq.reverse)
    (Z : Row.Engine hm (returned jobs (n^50) V) G (layout o I z) B)
    (j : History (jobs.map Job.batch)) : Row.Output (startRow hm mark B auth size I j) hI := by
  let t := first hm mark B auth size pos ok I j
  let s : Schedule t.1.A := cast (congrArg (fun r => Schedule r.A) t.2.symm)
    (show Schedule (startRow hm mark B auth size I j).A from ⟨[()],fun _ => List.mem_singleton.mpr rfl⟩)
  let sched := enum (Flow.rows I u.kept F)
  let a := Row.loop Z hI sched t.1 s heights B.order
    (fun _ h => List.mem_reverse.mp h) (by rw [list_strip]; exact within o)
  exact cast (congrArg (fun r => Row.Output r hI) t.2) a

include pos ok in
def produce (I : ℕ) (hI : 0 < I)
    (heights : Heights lo hi o.seq.reverse)
    (Z : Row.Engine hm (returned jobs (n^50) V) G (layout o I z) B) :
    {y : Scripted u I F G // y.Correct hI (begin hm mark B auth size).flow} := by
  let all := card hm mark B auth size pos ok I hI heights Z
  let f := layout o I z
  let put := fun j => (all j).put
  have done := fun j => (all j).done
  let e : Addresses u I F G := fun j => ⟨fun v => put j v.1 v.2,by
    rintro ⟨w,y⟩ ⟨v,t⟩ (eq : put j w y = put j v t)
    have h := B.reads ((done j w y).1)
    rw [show (all j).put w y = (all j).put v t from eq] at h
    have g := (B.log j).same h (B.reads (done j v t).1)
    subst v
    rw [(put j w).injective eq]⟩
  let a : Cut.Script f (jobs.map Job.batch) := fun p j => (all j).a p
  refine ⟨⟨o,f,a,e,?_⟩,?_⟩
  · intro p hp j w y
    let v := (f.symm (put j w y)).1
    have h : B.Fits w v := (done j w y).1
    refine ⟨(B.ticket p w).got,?_⟩
    change p.2.check (((all j).a p).code ∘ p.2.past) (p.2.join.symm v) = _
    have issued := (all j).chosen p (List.mem_reverse.mpr hp) w y
    change ((all j).a p).code (p.2.past (p.2.join.symm v).1) = _ at issued
    rw [Cut.check,Function.comp_apply,issued]
    exact (B.ticket p w).read (h p hp)
  · intro j w y
    have ready := initial_test hm mark B auth size hI (all j).a (put j) (done j) w y
    simp only [physical,Cut.run,List.map_map,Function.comp_def]
    simp only [output,List.reverse_reverse,scalar] at ready
    exact ready

include pos ok in
def witness (I : ℕ) (hI : 0 < I)
    (heights : Heights lo hi o.seq.reverse)
    (Z : Row.Engine hm (returned jobs (n^50) V) G (layout o I z) B) :
    Space.TrimmedBlock n d (Flow.Crop.reader (LiveCap.Inventory.select hm u.hn z)) I pos q ok := by
  let v := produce hm mark B auth size pos ok I hI heights Z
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
  have picked := eq
  rw [← good] at picked
  have ready : v.val.Correct hI ret := Eq.mpr (congrArg (v.val.Correct hI) good) v.property
  unfold Space.TrimmedBlock
  rw [Flow.Crop.reader_block _ _ _ _ _ _ picked]
  exact buildChart v.val.o v.val.f v.val.a v.val.e hI _ v.val.recog ready

end Front
end ThinMatmul.LiveChart
