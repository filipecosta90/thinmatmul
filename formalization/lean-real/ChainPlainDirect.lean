import ChainPlainHistory
import VectorBranchActual

/-! The direct reader supplies all three rows on every job. It needs
no assumption about grade or row sparsity beyond the job bounds. -/
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra GroupSize
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt)
open PackedBranch (Group Job Shapes batches config)
open PackedFourier (Ticket loan played)
open SingleRun (Three)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L M p m : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (small : m ≤ 2^commonBits n) (reader : Group.Reader (K R.1))

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem direct_history (hm : 1001 ≤ M) :
    b.VectorHistory R small (Group.direct (K R.1)) M := by
  intro t bs U W g hl I seen _ _ pos
  let r := b.arrays R.1 false
  have fit := b.fits hm seen
  have depth := b.steps hm hl
  exact ⟨VectorBranch.plain b.path.built R g pos hl small r I _ _ fit depth,
    VectorBranch.right b.path.built R g pos hl small r I _ _ fit depth,
    VectorBranch.out b.path.built R g pos hl small r I _ _ fit depth⟩

include small in
theorem direct_ready (hm : 1001 ≤ M) :
    b.Ready R (Group.direct (K R.1)) 7 (2^(M*d)) (2^(M*d)) (n^29)
      (carried (due n d M (paddedAt w))) false :=
  b.ready_plain R small _ hm (b.direct_history R small hm)

end
end ThinMatmul.BudgetTransfer.Packed
