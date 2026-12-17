import Adaptive
import LiveStart
import LiveLoop

/-! Combine the aligned block reader, the two companion circuits
and the per-window crossings. No global choice of charts or
additional numerical estimate is an input to the reduction. -/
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

theorem comparison (cross : Crossing) (hI : 0 < I)
    (heights : Heights lo hi o.seq.reverse) :
    Matches hI o (begin hm mark B auth size).flow := by
  let f := layout o I z
  let sched := image ((BlockVariance.tuples u.word).pair (Schedule.fin (u.passive I F))) f
  have bounds : Within o.seq.reverse (strip o.seq.reverse).length := by
    rw [list_strip]; exact within o
  have all := fun j => Row.execute_all (startRow hm mark B auth size I j)
    hI sched cross heights B.order (fun _ h => List.mem_reverse.mp h) bounds
  let A := fun j => (all j).choose
  let put := fun j => (all j).choose_spec.choose
  have code := fun j => (all j).choose_spec.choose_spec.1
  have done := fun j => (all j).choose_spec.choose_spec.2
  let e : Addresses u I F G := fun j => ⟨fun x => put j x.1 x.2,by
    rintro ⟨w,y⟩ ⟨v,t⟩ (eq : put j w y = put j v t)
    have h := B.reads ((done j w y).1)
    rw [eq] at h
    have g := (B.log j).same h (B.reads (done j v t).1)
    subst v
    rw [(put j w).injective eq]⟩
  let a : Cut.Script f (jobs.map Job.batch) := fun p j => A j p
  refine ⟨f,a,e,?_,?_⟩
  · intro p hp j w y
    let x := (f.symm (put j w y)).1
    have h : B.Fits w x := (done j w y).1
    have prior : B.Past p w x := fun r hr _ => h r hr
    refine ⟨(B.ticket p w).got,?_⟩
    change p.2.check ((A j p).code ∘ p.2.past) (p.2.join.symm x) = _
    have issued := B.issued_at hp prior
    unfold Log.prev at issued
    have eq : (A j p).code = B.issued j p := code j p
    rw [Cut.check,Function.comp_apply,eq,issued]
    exact (B.ticket p w).read (h p hp)
  · intro j w y
    have ready := initial_test hm mark B auth size hI (A j) (put j) (done j) w y
    simp only [physical,Cut.run,List.map_map,Function.comp_def]
    simp only [output,List.reverse_reverse,scalar] at ready
    exact ready

theorem routed (cross : Crossing) : RoutedBlocks := by
  intro n d m s F G jobs V hm z q u mark
  obtain ⟨o,B,auth⟩ := original mark
  obtain ⟨lo,hi,size,_,time⟩ := heights mark o
  exact ⟨_,realizes_of_coincides o (begin hm mark B auth size).flow
    (begin_ready hm mark B auth size)
    (fun _ hI => comparison hm mark B auth size cross hI time)⟩

theorem construction_of_crossing (cross : Crossing) : BudgetTransfer.Construction :=
  construction (routed cross)

end Front
end
end ThinMatmul.LiveChart
