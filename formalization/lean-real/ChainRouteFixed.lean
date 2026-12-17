import Adaptive
import ChainRouteHeld
import RouteCoverage
import ChainRouteActual
import LiveBridge
import LiveSpots
import RouteStep
import LiveOutside

/-! A held X job changes the two other coordinates. Its X row
appears at exactly the same physical position on both sides. -/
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

variable (T : Ticket z p) (b : Inside z x (e::es) y)
    (a : PackedBranch.Layout s j) (h : Rank j.batch) (r : Match (cfg n z) e method)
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
    (covers : Covers (pass.run m hI) T.got b.pre.length
      (Flow.rows I V a.start) (Front.address (old.trans physical))
      (Flow.rows I ((play y a r).leave a h) (a.next h)) (Front.address (new.trans physical)))
    (held : j.batch.held = 0)

include old_spots new_spots lt hit batch held in
theorem same_spot (v : First I V a.start)
    (w : First I ((play y a r).leave a h) (a.next h))
    (i : v.val.1 = w.val.1)
    (e₂ : v.val.2.1.val = w.val.2.1.val)
    (e₁ : v.val.2.2.1.val = w.val.2.2.1.val)
    (mono : v.val.2.2.2 = w.val.2.2.2) : old v = new w := by
  obtain ⟨p₂,d₂,u₂⟩ := b.unpack_other a h r 2 (by omega) _ _ e₂
  obtain ⟨p₁,d₁,u₁⟩ := b.unpack_other a h r 1 (by omega) _ _ e₁
  have deck : (b.back I a.start v).2.1 =
      ((b.advance a h r).back I (a.next h) w).2.1 :=
    congrArg₂ (chooseDeck z s (stamps n p.1)) d₂ d₁
  have sameU : (fun (d : Bool) i => if d then ((b.back I a.start v).2.2.2.1 i).val
      else ((b.back I a.start v).2.2.1 i).val) =
      (fun (d : Bool) i => if d then (((b.advance a h r).back I (a.next h) w).2.2.2.1 i).val
      else (((b.advance a h r).back I (a.next h) w).2.2.1 i).val) := by
    funext d i
    cases d
    · exact u₁ i
    · exact u₂ i
  apply Prod.ext
  · rw [(old_spots v).1,(new_spots w).1]
    exact Prod.ext i (Prod.ext p₂ (Prod.ext p₁
      (congrArg₂ (chooseDeck z s (stamps n p.1)) d₁ d₂)))
  have pre := (old_spots v).2
  rw [deck,sameU,mono] at pre
  exact at_unique (Nat.le_of_lt lt) pre
    (T.previous m hit ((congrArg (·.held) batch).trans held) (new_spots w).2)

include old_spots new_spots lt hit batch held in
theorem held_base :
    Step (Flow.rows I V a.start) (Flow.rows I ((play y a r).leave a h) (a.next h))
      (Front.address (old.trans physical)) (Front.address (new.trans physical))
      (PackedBranch.Parallel.Test.entry (play y a r) I a h) id := by
  let R := y j.batch.held
  let i := pair R.addrP.code (Numeral.pending s n k (es ++ ts)).code
  let j₀ := LiveCap.Inventory.opening (V:=V) method R.w R.addr (slot (s:=s) (k:=k) (n:=n) (es:=es++ts) r)
  apply stepX (V:=V) a method R.w i j₀ h held
  intro w hw
  let o : First I V a.start :=
    ⟨sourceX (V:=V) a method R.w i j₀ h held w,sourceX_mem a method R.w i j₀ h held w hw⟩
  have eq := T.same_spot b a h r old new old_spots new_spots lt hit batch held o ⟨w,hw⟩
    rfl rfl rfl rfl
  refine (Front.address_val _ (⟨w,hw⟩ : First I ((play y a r).leave a h) (a.next h))).trans ?_
  exact Eq.trans (congrArg (fun t => some (physical t)) eq.symm) (Front.address_val (old.trans physical) o).symm

end
end ThinMatmul.LiveChart.Ticket
