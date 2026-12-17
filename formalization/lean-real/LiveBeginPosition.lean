import Adaptive
import LiveBegin
import LivePorts

/-! Before the first window, every selected stamp is still on the
board. There is no tape of completed labels. -/
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots Plan)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory (Board Mapped Path stamps baseWidths renew policyPair)
open Cut (Piece)
open PackedLink (natural)
noncomputable section
variable {m n d s k : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀} {ps : List (Piece u F₀)}
    {q : Plan s jobs F G} {f : Flow (K hm) s W q V}
open RunClock (Counts)
open PackedHistory (History)
open PackedBranch (returned)
open IntegralAlgebra.VectorBranch
open LiveCap.Inventory (Deck)
namespace Front
variable {c : Counts} {b : ℕ}
variable {o : Cut.Order u F₀} {q₀ : Plan s jobs₀ F₀ G}
    (hm : 0 < m) (mark : LiveCap.Marked (cfg n z) u.chunk q₀)
    (B : Book z o) (auth : Auth z o B q₀) {hi : ℕ}
    (size : ∀ i, (F₀ i).x = 2^hi)

def begin_position (I : ℕ) : Position (layout o I z) (begin hm mark B auth size) where
  put := Function.Embedding.refl _
  old _ _ := []
  law y := by
    change First I u.kept F₀ at y
    change serial u.word ((layout o I z).symm y).1 =
      serial _ (spool o.seq.reverse (selected z (begin hm mark B auth size).row y)) ++ []
    erw [initial o z y,begin_selected hm mark B auth size y,List.append_nil]
    exact (castOrder (list_strip o)).list _

theorem begin_put (I : ℕ) (y : First I u.kept F₀) :
    (begin_position hm mark B auth size I).put y = y := rfl

end Front

end
end ThinMatmul.LiveChart
