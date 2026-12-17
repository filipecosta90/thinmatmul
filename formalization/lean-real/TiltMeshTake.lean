import TiltMeshColumn
import SeedDecision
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

open MultiTensor (member mem_pair)
open Interpolate (Labels Reorders)
open MultiState
open BatchCanonical (Held)
open VectorBranch.Routing (readOld_inj readHeld_inj unpackX_inj unpackY_inj)
namespace Routing
def borrow (I a b r : ℕ) (room : Q*(p+1)^s ≤ V) :
    Routing (PackedBranch.take (K hm) I a b r room) := by
  simp only [Routing,PackedBranch.take,MultiTensor.route]
  exact ⟨injMap readHeld (fun x _ => held_mem.mpr fun i => (x.1 i).isLt) readHeld_inj,
    injMap (readOld room) (fun y _ => old_member room y) (readOld_inj room),
    injMap (readOld room) (fun z _ => old_member room z) (readOld_inj room)⟩

variable {v w : Labels s} {π : Fin s → Fin s}

def refund (I a b c : ℕ) (perm : Reorders π) (eq : v = w ∘ π)
    (fit : D ≤ (positions Q p v).length) :
    Routing (PackedBranch.give (K hm) I a b c π perm eq fit) := by
  simp only [Routing,PackedBranch.give,MultiTensor.route]
  exact ⟨subMap (unpackX π a) (fun _ _ => mem_pair (Panel.indices_cover ..) (List.mem_finRange _))
      (fun _ hx _ hy => unpackX_inj perm (held_mem.mp hx) (held_mem.mp hy)),
    injMap (unpackY π fit) (fun y h => unpackY_mem π fit eq _ y (member (member h).2).2)
      (unpackY_inj perm fit),
    injMap (unpackY π fit) (fun z h => unpackY_mem π fit eq _ z (member (member h).2).2)
      (unpackY_inj perm fit)⟩


end Routing
end ThinMatmul.IntegralAlgebra.Recover
