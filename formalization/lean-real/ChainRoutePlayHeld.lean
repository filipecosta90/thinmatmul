import Adaptive
import ChainRouteFixed

/-! A held X step at the actual physical addresses, including the
zero coefficients outside the incoming table. -/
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

theorem play_held (T : Ticket z p) (b : Inside z x (e::es) y)
    (a : PackedBranch.Layout s j) (h : Rank j.batch) (r : Match (cfg n z) e method)
    (_exact : ExactMethod method)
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
    (_roots : stepInfo.roots = a.active.roots.map Fin.val)
    (_rank : T.got[b.pre.length]?.getD [] = (a.active.exchange h).map Fin.val)
    (_widths : ∀ w : Bool, (y (if w then 2 else 1)).w = T.widths b.pre.length w)
    (covers : Covers (pass.run m hI) T.got b.pre.length
      (Flow.rows I V a.start) (Front.address (old.trans physical))
      (Flow.rows I ((play y a r).leave a h) (a.next h)) (Front.address (new.trans physical)))
    (held : j.batch.held = 0) :
    Step (Flow.rows I V a.start) (Flow.rows I ((play y a r).leave a h) (a.next h))
      (Front.address (old.trans physical)) (Front.address (new.trans physical))
      (PackedBranch.Parallel.Test.entry (play y a r) I a h)
      (operator hm (pass.run m hI) T.got sched b.pre.length) := by
  have base := T.held_base b a h r old new old_spots new_spots physical lt hit batch held
  refine ⟨operator_linear ..,?_⟩
  intro w hw
  funext i
  by_cases seen : ∃ v ∈ Flow.rows I V a.start, Front.address (old.trans physical) v = some i
  · obtain ⟨v,hv,eq⟩ := seen
    let vin : First I V a.start := ⟨v,hv⟩
    let wout : First I ((play y a r).leave a h) (a.next h) := ⟨w,hw⟩
    have addr := Front.address_val (old.trans physical) vin
    have first : physical (old vin) = i := Option.some.inj (addr.symm.trans eq)
    subst i
    refine Eq.trans ?_ (congrFun (base.column w hw) (physical (old vin)))
    change operator _ _ _ _ _
      (basis (Front.address (new.trans physical) wout.val)) _ =
      basis (Front.address (new.trans physical) wout.val) _
    rw [Front.address_val]
    exact T.part_fixed m pass hI key physical chart issued sched hit
      ((congrArg (·.held) batch).trans held) (old_spots vin).2 (old vin).1
      (new wout).1 (new wout).2
  have miss : ∀ v ∈ Flow.rows I V a.start, Front.address (old.trans physical) v ≠ some i :=
    fun v hv h => seen ⟨v,hv,h⟩
  exact (off_rows _ _ sched _ covers w hw i miss).trans
    (PackedBranch.Parallel.Physical.unseen miss _).symm

end
end ThinMatmul.LiveChart.Ticket
