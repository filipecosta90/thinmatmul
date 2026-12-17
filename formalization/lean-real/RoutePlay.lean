import Adaptive
import RouteTick
import ChainRoutePlayHeld

/-! Each actual job in a window has exactly its scheduled, transported X action
on the preserved physical addresses. The conclusion includes every inaccessible
input coordinate and all three possible held legs. -/
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Shapes Dots Plan config)
open PackedBranch.Parallel (Method Flow Split)
open PackedBranch.Parallel.Physical (Step basis)
open IntegralAlgebra (K extension)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
open PackedHistory (Policy History Batch Rank)
open ReaderPolicy (ideal)
open scoped Classical
noncomputable section
variable {m n d s k I t : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀} {ps : List (Piece u F₀)}
    {A₀ : Dots} {e : Stamp} {es ts : List Stamp}
    {x : Board s n k (stamps n p.1 ++ ts) A₀} {y : Board s n k ((e::es) ++ ts) V}
    {j : Job} {method : Method (K hm) j}
    {f : Layout u I F₀} {stepInfo : ReaderPolicy.Frame ℕ}

theorem play_step
    (T : Ticket z p) (b : Inside z x (e::es) y)
    (a : PackedBranch.Layout s j) (h : Rank j.batch) (r : Match (cfg n z) e method)
    (exact : ExactMethod method)
    (old : First I V a.start ↪ Waiting I x × p.2.Local)
    (new : First I ((play y a r).leave a h) (a.next h) ↪ Waiting I x × p.2.Local)
    (old_spots : T.Spots b m b.pre.length old)
    (new_spots : T.Spots (b.advance a h r) m (b.pre.length+1) new)
    (pass : p.2.Pass f) (hI : 0 < I)
    (key : Waiting I x ↪ p.2.Other I)
    (physical : Waiting I x × p.2.Local ↪ First I u.kept F₀)
    (chart : ∀ i l, pass.axis.chart.run (key i,l) = physical (i,l))
    (issued : ∀ i, pass.issued (key i) = T.code)
    (sched : Schedule (First I u.kept F₀))
    (lt : b.pre.length < (stamps n p.1).length)
    (hit : ideal T.reader T.ranks [] b.pre.length = some stepInfo)
    (batch : stepInfo.batch = j.batch)
    (roots : stepInfo.roots = a.active.roots.map Fin.val)
    (rank : T.got[b.pre.length]?.getD [] = (a.active.exchange h).map Fin.val)
    (widths : ∀ w : Bool, (y (if w then 2 else 1)).w = T.widths b.pre.length w)
    (covers : Covers (pass.run m hI) T.got b.pre.length
      (Flow.rows I V a.start) (Front.address (old.trans physical))
      (Flow.rows I ((play y a r).leave a h) (a.next h)) (Front.address (new.trans physical))) :
    Step (Flow.rows I V a.start) (Flow.rows I ((play y a r).leave a h) (a.next h))
      (Front.address (old.trans physical)) (Front.address (new.trans physical))
      (PackedBranch.Parallel.Test.entry (play y a r) I a h)
      (operator hm (pass.run m hI) T.got sched b.pre.length) := by
  by_cases held : j.batch.held = 0
  · exact play_held T b a h r exact old new old_spots new_spots pass hI key physical chart issued sched
      lt hit batch roots rank widths covers held
  by_cases first : j.batch.held = if j.sw then 1 else 2
  · exact tickY T b a h r exact old new old_spots new_spots pass hI key physical chart issued sched
      lt hit batch roots rank widths covers first
  refine tickZ T b a h r exact old new old_spots new_spots pass hI key physical chart issued sched
      lt hit batch roots rank widths covers ?_
  cases e : j.sw <;> simp [e] at first ⊢ <;> omega

end
end ThinMatmul.LiveChart.Ticket
