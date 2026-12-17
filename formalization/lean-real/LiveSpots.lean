import Adaptive
import LiveInside
import ChainRouteAt

/-! The address at a tick has a passive part and an actual physical
slot. Its coordinates are read directly from the two live registers. -/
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

def Spots (m t : ℕ) (emb : First I V F ↪ Waiting I x × p.2.Local) : Prop :=
  ∀ a, (emb a).1 = (b.back I F a).1 ∧
    T.At m t (b.back I F a).2.1 a.val.2.2.2
      (fun w i => if w then ((b.back I F a).2.2.2.1 i).val else
        ((b.back I F a).2.2.1 i).val) (emb a).2

end Ticket
end
end ThinMatmul.LiveChart
