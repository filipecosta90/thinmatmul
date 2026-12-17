import TiltMeshFamily

set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active History)
open PackedRestriction (Siblings Node Tree)
open PackedBranch
attribute [local instance high] wired
variable {m P B I Q V D s t d a b c r p n u v : ℕ} {hm : 0 < m}
    {w : Batch} {R : Type} [DecidableEq R]

open MultiState (Config)
namespace Direct
variable {j : Job}
def acceptedNode (a : Layout s j) (I : ℕ) (V : Dots) (small : (j.p+3)*(j.p+1) ≤ P ∧ 2*(j.p+1) ≤ 2^B) :
    Oriented P B (a.node (K hm) I V) := by
  let Q := V j.batch.held
  let c : Family P B j.batch.s (unsorted (BinarySplit.laws (K hm) j.size) a.active
    (Nat.le_refl (Q*j.entry)) (Nat.le_refl (Q*j.exit)) I
    (dotU j.batch j.sw V) (dotW j.batch j.sw V) a.split a.rest) := by
    unfold unsorted
    exact configurations _ _ _ _ _ _ _ _ _ _ _ _ small.1 small.2
  apply Oriented.transport (Oriented.orient j.sw c)
  · rw [j.times_before]
    exact congrArg (fun z => Config.tensor z (K hm)) (placed ..)
  · funext i
    rw [j.times_after]
    exact congrArg (fun z => Config.tensor z (K hm)) (placed ..)
  · unfold Layout.node
    refine HEq.trans (mpr_h ..) ?_
    refine HEq.trans (mpr_h ..) ?_
    exact mp_h ..

end Direct
end ThinMatmul.IntegralAlgebra.Recover
