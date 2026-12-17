import Adaptive
import LiveArrangeBase
import ChainRouteBuild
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

theorem arrange (ok : T.InPlace b t F) (m I : ℕ) :
    ∃ e : First I V F ↪ Waiting I x × p.2.Local, T.Spots b m t e :=
  T.arrange_with b I (fun v => T.at_exists m (InPlace.bound T b ok) (T.allowed_back b ok v))

theorem arranged (m : ℕ) (x : Board s n k (stamps n p.1 ++ ts) A₀)
    {V : Dots} {F : Shapes s} {es : List Stamp} {y : Board s n k (es ++ ts) V}
    (b : Inside z x es y) (t I : ℕ) (ok : T.InPlace b t F) :
    ∃ e : First I V F ↪ Waiting I x × p.2.Local, T.Spots b m t e ∧
      ∀ e' : First I V F ↪ Waiting I x × p.2.Local, T.Spots b m t e' → e' = e := by
  obtain ⟨e,h⟩ := T.arrange b ok m I
  exact ⟨e,h,fun e' h' => T.unique_spots b ok h' h⟩

end Ticket
end
end ThinMatmul.LiveChart
