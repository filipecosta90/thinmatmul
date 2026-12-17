import StraightPanelEmit

namespace ThinMatmul.Straight
open MultiTensor (delta pick pair_sum mul_sum sum_mul congr_sum)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch Keys blocks blocks_nd)
open FiniteFormula (grid grid_nd)
open Copies (major minor join_split sum_blocks)
open scoped Classical
variable {I x y k r e a b c u v : Nat}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))
open IntegerGates (Plain)

namespace Tray
variable {d : Nat} (P : MM a b c) (T : Tray P.W I d) (F : ListForm Int (Target I x y k) r e)
  (B : Batch F u v) (hx : 0<x) (hk : 0<k)

variable [DecidableEq P.W]

def expandedCode (hu : 0<u) {t : Nat} (ht : 0<t) (C : MM u v t) :
    MM (a*x*u) (b*y*v) (c*k) :=
  (stages P T F B hx hk).build (sendFirst P T F B) (sendRight P T F B)
    (receive P T F B hx hk) hu ht C

set_option maxHeartbeats 600000 in
theorem expandedCode_spec (ok : P.Correct) (good : F.multiple id 1)
    (first : Plain B.first.gates) (right : Plain B.right.gates) (out : Plain B.decode.gates)
    (hu : 0<u) {t : Nat} (ht : 0<t) (C : MM u v t) (test : C.Correct) :
    let Q := expandedCode P T F B hx hk hu ht C
    Q.Correct ∧ ∃ groups,
      groups*t ≤ (P.products*(x*y)+d*e)*t+d*r ∧ Q.products = groups*C.products ∧
      Q.work ≤ groups*C.work +
        (u*v*(x*y)*P.x.gates.length + v*(y*k)*P.y.gates.length + u*(x*k)*P.z.gates.length) +
        d*(B.first.cost + v*B.right.cost + u*B.decode.cost) := by
  let f := stages P T F B hx hk
  obtain ⟨sx,ex⟩ := first_spec P T F B hx hk first
  obtain ⟨sy,ey⟩ := right_spec P T F B hx hk right
  obtain ⟨sz,ez⟩ := receive_spec P T F B hx hk out
  obtain ⟨hq,g,w⟩ := f.build_spec (sendFirst P T F B) (sendRight P T F B)
    (receive P T F B hx hk) hu ht C (valid P T F B hx hk ok good) ex ey ez test
  rw [sx,sy,sz] at w
  refine ⟨hq,(f.tasks t).length,?_,g,Nat.le_trans (Nat.le_of_eq w) ?_⟩
  · refine Nat.le_trans (PowerFormula.Group.grouping f.key f.wires.entries f.pool.entries
      f.no_keys t) ?_
    change f.pool.size * t + f.wires.size ≤ _
    simp [f,stages,Bilinear.products]
  · simp only [Nat.left_distrib]
    exact Nat.le_of_eq (by ac_rfl)

end Tray
end ThinMatmul.Straight
