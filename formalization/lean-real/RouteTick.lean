import Adaptive
import RouteMatches
import RouteTable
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
open PackedBranch.Parallel

set_option maxHeartbeats 1200000 in
theorem tickY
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
      (Flow.rows I ((play y a r).leave a h) (a.next h)) (Front.address (new.trans physical)))
    (side : j.batch.held = if j.sw then 1 else 2) :
    Step (Flow.rows I V a.start) (Flow.rows I ((play y a r).leave a h) (a.next h))
      (Front.address (old.trans physical)) (Front.address (new.trans physical))
      (PackedBranch.Parallel.Test.entry (play y a r) I a h)
      (operator hm (pass.run m hI) T.got sched b.pre.length) := by
  have live : 0 ≠ j.batch.held := by rw [side]; split <;> decide
  have meet : Match (cfg n z) (stamps n p.1)[b.pre.length] method := by
    exact (current b lt).symm ▸ r
  have size := width_axis b widths live
  refine Physical.at_points (operator_linear ..) (Flow.nd ..) (isolated _)
    ?_ (off_rows _ _ sched _ covers)
  intro w hw v hv i hi
  let vv : First I V a.start := ⟨v,hv⟩
  let ww : First I ((play y a r).leave a h) (a.next h) := ⟨w,hw⟩
  have first : physical (old vv) = i := Option.some.inj
    ((Front.address_val (old.trans physical) vv).symm.trans hi)
  subst i
  have endRow : Front.address (new.trans physical) w = some (physical (new ww)) :=
    Front.address_val (new.trans physical) ww
  let W := (y j.batch.held).w
  let E := enum y j.batch.held
  let J := enters y r
  obtain ⟨v₀,w₀,X,Y,c,d,i,k,_,_,src,dst,formula⟩ :=
    allY (V:=V) a method W E J h side v hv w hw
  rw [Inside.raw_one _ _ _ _ _ side] at src dst
  obtain ⟨meas,same⟩ := b.measured a h r v₀ w₀ live
    (fun t => (X t).val) (fun t => (Y t).val) c d i k vv ww src dst
  obtain ⟨eb,hb⟩ := observed b vv old old_spots
  obtain ⟨ea,ha⟩ := observed (b.advance a h r) ww new new_spots
  have entry := read_table hm pass hI key physical chart issued sched lt hit batch roots rank
    live meet.stamp.stride hb ha (List.ofFn (localY a method W h v₀ w₀ X Y)).prod same
  have result := entry (fun nz l g hg div => by
      have src := congrFun meas.src l
      have dst := congrFun meas.dst l
      change (b.eyes vv).M (a.position l) = (X l).val at src
      change ((b.advance a h r).eyes ww).M (a.position l) = (Y l).val at dst
      rw [src,dst]
      exact sumY a method W h side r exact v₀ w₀ X Y nz l g hg div)
    (fun π ρ sl ledger cond => localY_entry sl X Y c d i k
      (matchesY π ρ hit batch sl ledger X Y side lt meet exact size meas) cond)
  rw [← ea,← eb] at result
  rw [endRow]
  refine Eq.trans result ?_
  exact ((formula.trans (tested _ _ _ _ _ (same_test a method W E h v₀ w₀ c d i k)))).symm


set_option maxHeartbeats 1200000 in
theorem tickZ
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
      (Flow.rows I ((play y a r).leave a h) (a.next h)) (Front.address (new.trans physical)))
    (side : j.batch.held = if j.sw then 2 else 1) :
    Step (Flow.rows I V a.start) (Flow.rows I ((play y a r).leave a h) (a.next h))
      (Front.address (old.trans physical)) (Front.address (new.trans physical))
      (PackedBranch.Parallel.Test.entry (play y a r) I a h)
      (operator hm (pass.run m hI) T.got sched b.pre.length) := by
  have live : 0 ≠ j.batch.held := by rw [side]; split <;> decide
  have meet : Match (cfg n z) (stamps n p.1)[b.pre.length] method := by
    exact (current b lt).symm ▸ r
  have size := width_axis b widths live
  refine Physical.at_points (operator_linear ..) (Flow.nd ..) (isolated _)
    ?_ (off_rows _ _ sched _ covers)
  intro w hw v hv i hi
  let vv : First I V a.start := ⟨v,hv⟩
  let ww : First I ((play y a r).leave a h) (a.next h) := ⟨w,hw⟩
  have first : physical (old vv) = i := Option.some.inj
    ((Front.address_val (old.trans physical) vv).symm.trans hi)
  subst i
  have endRow : Front.address (new.trans physical) w = some (physical (new ww)) :=
    Front.address_val (new.trans physical) ww
  let W := (y j.batch.held).w
  let E := enum y j.batch.held
  let J := enters y r
  obtain ⟨v₀,w₀,X,Y,c,d,i,k,_,_,src,dst,formula⟩ :=
    allZ (V:=V) a method W E J h side v hv w hw
  rw [Inside.raw_two _ _ _ _ _ side] at src dst
  obtain ⟨meas,same⟩ := b.measured a h r v₀ w₀ live
    (fun t => (X t).val) (fun t => (Y t).val) c d i k vv ww src dst
  obtain ⟨eb,hb⟩ := observed b vv old old_spots
  obtain ⟨ea,ha⟩ := observed (b.advance a h r) ww new new_spots
  have entry := read_table hm pass hI key physical chart issued sched lt hit batch roots rank
    live meet.stamp.stride hb ha (List.ofFn (localZ a method W h v₀ w₀ X Y)).prod same
  have result := entry (fun nz l g hg div => by
      have src := congrFun meas.src l
      have dst := congrFun meas.dst l
      change (b.eyes vv).M (a.position l) = (X l).val at src
      change ((b.advance a h r).eyes ww).M (a.position l) = (Y l).val at dst
      rw [src,dst]
      exact sumZ a method W h side r exact v₀ w₀ X Y nz l g hg div)
    (fun π ρ sl ledger cond => localZ_entry sl X Y c d i k
      (matchesZ π ρ hit batch sl ledger X Y side lt meet exact size meas) cond)
  rw [← ea,← eb] at result
  rw [endRow]
  refine Eq.trans result ?_
  exact ((formula.trans (tested _ _ _ _ _ (same_test a method W E h v₀ w₀ c d i k)))).symm


end
end ThinMatmul.LiveChart.Ticket
