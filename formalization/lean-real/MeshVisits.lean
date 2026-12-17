import MeshVisitTree
import MeshWork

/-! Total replay charge for any eleven instructions admitted by the
integer descriptor. This includes intermediate programs and the local
arithmetic bill for every batched node. -/
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000
set_option maxRecDepth 5600
namespace ThinMatmul.Aspect.Mesh
variable {a b c M : ℕ} {ad : Filtered 150001}

def visitDegree (k : ℕ) := stagePower 66000110 k + 5
def feeDegree (k : ℕ) := 83*11 + visitDegree k

namespace Script

theorem visits_eleven (meter : Meter 150001 ad) (p : Script 150001 ad a b c)
    (small : ∀ j∈p.args, j≤M) (len : p.length ≤ 11) :
    p.visits meter ≤ (M+2)^visitDegree meter.degree := by
  have plain : 2*p.length ≤ (M+2)^5 :=
    (show 2*p.length ≤ 2^5 by omega).trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _)
  have q := visit_tree (e:=66000110) meter (by decide)
    (fun w sw hw => work_eleven w sw hw) p small len
  refine q.trans ?_
  rw [visitDegree,pow_add,mul_comm ((M+2)^_)]
  exact Nat.mul_le_mul_right _ plain

theorem fee_eleven (meter : Meter 150001 ad) (p : Script 150001 ad a b c)
    (small : ∀ j∈p.args, j≤M) (len : p.length ≤ 11) :
    p.fee meter ≤ (M+2)^feeDegree meter.degree := by
  rw [fee,feeDegree,pow_add]
  exact Nat.mul_le_mul ((p.candidates_by_length small).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ len)))
    (visits_eleven meter p small len)

end Script
end ThinMatmul.Aspect.Mesh
