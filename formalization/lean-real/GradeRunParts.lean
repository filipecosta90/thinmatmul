import GradeParts

/-! Use the actual grouped tape, including the dependent transport
from its flattened list to the original axes. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open ColumnX Layer SpareCopies
open Population (ell)
variable {m n d t : ℕ} {hm : 0 < m}

theorem replaceAxes {l r : List (ColumnX.Axis hm)} {a : ℕ → List Form}
    (e : l = r) (x : Writes l n d t) (h : Priced x a) :
    Priced (Eq.mp (congrArg (fun u => Writes u n d t) e) x) a := by
  subst r
  exact h

theorem partition_price (l : List (ColumnX.Axis hm)) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (small : m ≤ 2^SmoothOrders.commonBits n) (pos : 0 < d)
    (z : Decisions l) (q : Good n l) :
    Priced (runParts l hn hu small pos z q).2.val
      (program n d (BlockVariance.parts (d*ell n^2) l)) := by
  have hp := Nat.mul_pos pos (Nat.pow_pos (Population.ell_pos n) (n:=2))
  have h := BlockVariance.parts_flat hp l
  have v : Priced _ _ := all_parts hn hu small (BlockVariance.parts (d*ell n^2) l)
    (h.symm ▸ z) (h.symm ▸ q) (BlockVariance.parts_short hp l)
  intro B b N e src dst enough k
  exact replaceAxes h _ v e src dst enough k

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
