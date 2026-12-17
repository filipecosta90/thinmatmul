import VectorBranchActual

/-!
# Polynomial fan-in for all three staged maps

Only the number of dot channels enters the fan-in bound. The
reserved column orders and monomial lengths do not affect it.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open PackedRestriction (box box_nd)
open PackedFourier (Ticket)
open PackedBranch (Shapes Dots Job Group batches)
open SingleRun (Three columns radix)
open SmoothOrders (Reserved needed lengthAt commonBits)
open ColumnX (grid)
open Body (wiresOf)
open ChainRows (Arrays Limit plainStages yStages zStages actual_bits)

noncomputable section
open Classical
variable {m n D t H M p s : ℕ}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ a.lists) (small : m ≤ 2^commonBits n)
  (r : Arrays (K res.1)) (I Q : ℕ) (cost : Limit)
  (fit : ∀ l ∈ bs, ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ Q ∧ 2*(j.p+1) ≤ 2^(n^29))
  (budget : 1 + depth (batches bs) ≤ cost.steps)

include fit budget

set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

theorem residueX :
    plainStages b₀ res g pos hl small (Group.direct (K res.1)) r I Q cost := by
  unfold plainStages
  intro l d L J ys z u _ _ dst q
  have read := (Compiled.byResidue (hm:=res.1) g fit J pos).1
  exact read.stages (SingleRun.radix_size n).1 z
    (box (L 2) d) (box (L 1) d) (box_nd ..) (box_nd ..) budget dst q

theorem residueY :
    yStages b₀ res g pos hl small (Group.direct (K res.1)) r I Q cost := by
  unfold yStages
  intro l d L J ys z u _ _ dst q
  have read := (Compiled.byResidue (hm:=res.1) g fit J pos).2.1
  exact read.stages (SingleRun.radix_size n).1 z
    (box (L 0) d) (box (L 2) d) (box_nd ..) (box_nd ..) budget dst q

theorem residueZ :
    zStages b₀ res g pos hl small (Group.direct (K res.1)) r I Q cost := by
  unfold zStages
  intro l d L J ys z u _ _ dst q
  have read := (Compiled.byResidue (hm:=res.1) g fit J pos).2.2
  exact read.stages (SingleRun.radix_size n).1 z
    (box (L 1) d) (box (L 0) d) (box_nd ..) (box_nd ..) budget dst q

end
end ThinMatmul.IntegralAlgebra.VectorBranch
