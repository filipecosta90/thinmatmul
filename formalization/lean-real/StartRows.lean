import ColumnIndices
import SeedBody
import WindowCoefficient

/-! Attach a comparison routine to each coordinate in schedule order.
Repeated occurrences use the same finite ordinal comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open SpareCopies Layer IntegralLayers WindowPower GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H P : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

def frame (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d) :
    Layout (Frame R d t) (Place n d) :=
  letI : DecidableEq (cells (radius n+1) (rows R t)) :=
    (Decisions.copies (roots R) t).cellsEq _
  Layout.ofSchedule (frameRows R d t) (frame_size R fit ht)

theorem frame_eq (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d) :
    frame R fit ht = embedFrame R fit ht := by
  unfold frame embedFrame
  congr 1
  exact Subsingleton.elim _ _

end ThinMatmul.IntegralAlgebra.Initial.Replay
