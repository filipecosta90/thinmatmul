import Adaptive
import LiveBook
import ChainRouteSegment

/-! The prefix relation follows the actual four exchanges of a
visit. Its continuation is the clock started at the state carried
by the remaining windows. -/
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
open PackedLink (natural active)
open LiveCap.Inventory (Segment)
open PackedHistory (Active)

theorem branch_segment {b : Batch} {ss rs bs : List Batch}
    {R : Policy ℕ rs} (A : Active (Fin s) b)
    (P : Rank b → Policy (Fin s) bs) (Q : Rank b → Policy (Fin s) ss)
    (h : Rank b) (v : History bs)
    (k : Segment (natural (P h)) v (natural (Q h)) R) :
    Segment (natural (RunClock.branch A P)) (h,v) (natural (RunClock.branch A Q)) R := by
  refine Segment.cons (PackedLink.active A) (natural (RunClock.branch A P)).2 h v
    (natural (RunClock.branch A Q)).2 ?_
  have next {ts : List Batch} (f : Rank b → Policy (Fin s) ts) :
      (natural (RunClock.branch A f)).2 ((PackedLink.active A).exchange h) = natural (f h) :=
    (PackedLink.step A (RunClock.branch A f).2 h).trans
      (congrArg natural (RunClock.follow A f h))
  rw [next,next]
  exact k

set_option maxHeartbeats 1500000 in
theorem prefix_clock (a : RunClock.Config) (xs ys : List Pair)
    (t : State s c) (v : History (a.batches xs c)) :
    Segment (natural (a.policy xs t)) v (natural (a.policy (xs++ys) t))
      (natural (a.policy ys (after a xs t v))) := by
  induction xs generalizing c with
  | nil => exact Segment.nil _
  | cons p xs ih =>
    obtain ⟨i,j,r,h,v⟩ := v
    simp only [List.cons_append,RunClock.Config.policy,RunClock.Config.play]
    apply branch_segment
    apply branch_segment
    apply branch_segment
    apply branch_segment
    exact ih _ _

abbrev Policies := Σ bs, Policy ℕ bs

def clockAt (a : RunClock.Config) (ps : List (Piece u F)) (t : State s c) : Policies :=
  ⟨_,natural (a.policy (ps.flatMap ticks) t)⟩

theorem prefix_window (a : RunClock.Config) (p : Piece u F) (ps : List (Piece u F))
    (t : State s c) (v : History (a.batches (ticks p) c)) {Q : Policy ℕ l}
    (eq : (⟨l,Q⟩ : Policies) = clockAt a (p::ps) t) :
    Segment (natural (a.policy (ticks p) t)) v Q
      (clockAt a ps (after a (ticks p) t v)).2 := by
  have h := prefix_clock a (ticks p) (ps.flatMap ticks) t v
  have e : Segment (natural (a.policy (ticks p) t)) v (clockAt a (p::ps) t).2
      (clockAt a ps (after a (ticks p) t v)).2 := h
  rw [← eq] at e
  exact e

def Auth (z : Adaptive) (o : Cut.Order u F) (B : Book z o) (q : Plan s jobs F G) :=
  (⟨_,natural q.policy⟩ : Policies) = clockAt (u:=u) (cfg n z) o.seq.reverse B.state

theorem original (mark : LiveCap.Marked (cfg n z) u.chunk q) :
    ∃ (o : Cut.Order u F) (B : Book z o), Auth z o B q := by
  obtain ⟨o,h⟩ := chronological mark
  obtain ⟨_,_,_,_,_,c,t,e,m⟩ := mark.policy
  refine ⟨o,⟨h,c,t,by rw [batches_eq,total]; exact e⟩,?_⟩
  have transport {l r : List Batch} (e : l = r) (P : Policy (Fin s) l) :
      (⟨r,natural (bs:=r) (e ▸ P)⟩ : Policies) = ⟨l,natural P⟩ := by
    subst r; rfl
  change (⟨_,natural q.policy⟩ : Policies) = ⟨_,natural ((cfg n z).policy _ t)⟩
  rw [m,total]
  exact transport _ _

end
end ThinMatmul.LiveChart
