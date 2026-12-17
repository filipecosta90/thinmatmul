import RouteFlow
import VectorBranchLocal
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
noncomputable section
open Classical
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}


def Heights (B : ℕ) (z : Method (K hm) j) (w : ℕ) :=
  ∀ q, (∀ y x, Bound (2^B) (((z.split.routed z.pos w).step q).maps.right y x)) ∧
       (∀ y x, Bound (2^B) (((z.split.routed z.pos w).step q).maps.out y x))

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
