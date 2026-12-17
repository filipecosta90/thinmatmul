import Adaptive
import LiveInPlace
import LivePaired
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots Plan Layout)
open PackedBranch.Parallel (Method Flow Split)
open IntegralAlgebra (K)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
open PackedHistory (Policy History Batch Rank)
noncomputable section
variable {m n d s k I t : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀} {ps : List (Piece u F₀)}
    {q : Plan s jobs F G} {f : Flow (K hm) s W q V}
    {A₀ : Dots} {e : Stamp} {es ts : List Stamp}
    {x : Board s n k (stamps n p.1 ++ ts) A₀} {y : Board s n k (es ++ ts) V}
    {j : Job} {method : Method (K hm) j}
namespace Ticket
variable (T : Ticket z p) (b : Inside z x es y)
open ReaderPolicy (choice ideal)
variable {y₀ : Board s n k ((e::es) ++ ts) V}
    (b₀ : Inside z x (e::es) y₀) (l : PackedBranch.Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e method) {f₀ : ReaderPolicy.Frame ℕ}

theorem InPlace.bound (ok : T.InPlace b t F) : t ≤ (stamps n p.1).length := by
  have e := congrArg List.length b.eq
  rw [List.length_append,ok.1] at e
  omega

theorem in_place_step (ok : T.InPlace b₀ t l.start)
    (hit : ideal T.reader T.ranks [] t = some f₀)
    (batch : f₀.batch = j.batch) (roots : f₀.roots = l.active.roots.map Fin.val)
    (rank : T.got[t]?.getD [] = (l.active.exchange h).map Fin.val) :
    T.InPlace (b₀.advance l h r) (t+1) (l.next h) := by
  obtain ⟨lt,eq⟩ := first_tick b₀
  rw [ok.1] at lt eq
  refine ⟨?_,?_,?_,?_⟩
  · change (b₀.pre++[e]).length = _
    rw [List.length_append,List.length_singleton,ok.1]
  · intro w
    exact advance_profile y₀ l h r T.reader (ReaderPolicy.Shared.params (Cut.D u p.1))
      T.ranks t w f₀ hit batch roots rank (parameters r eq) (ok.2.1 w)
  · intro i
    have shrink := root_change r.stamp l h i
    rw [ok.2.2.1 i] at shrink
    have he : (stamps n p.1)[t] = e := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans eq)
    rw [span,dite_eq_left lt,he,charge_at T l h hit batch roots rank,shrink,Nat.add_sub_cancel]
  · intro i₂ i₁ d c
    rw [b₀.paired l h r,ok.2.2.2,ok.1,earlier_succ T l h hit batch roots rank]

theorem allowed_back (ok : T.InPlace b t F) (v : First I V F) :
    T.Allowed t (b.back I F v).2.1 v.val.2.2.2
      (fun w i => if w then ((b.back I F v).2.2.2.1 i).val else
        ((b.back I F v).2.2.1 i).val) := by
  refine ⟨(InPlace.reach T b ok _ _).mp (b.reach_back v),?_,?_⟩
  · intro i
    rw [← ok.2.2.1 i]
    exact MultiState.scheduled.mp v.property i
  · intro w i
    rw [← ok.2.1 w]
    cases w
    · exact ((b.back I F v).2.2.1 i).isLt
    exact ((b.back I F v).2.2.2.1 i).isLt

end Ticket
end
end ThinMatmul.LiveChart
