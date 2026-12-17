import StraightRootsLoad
import StraightRootsRun

/-! Initial rank for all output orientations on the same arrays as the chain. -/
namespace ThinMatmul.Aspect.Scale
open IntegralAlgebra SmoothOrders PackedFourier ChainRows
open IntegralAlgebra.RootSteps (Slot load bound view select_load port wire wire_port slots slots_size ys zs pickY pickZ)
open IntegralAlgebra.BodyColumns (inv power power_raw power_bits inv_bits)
open IntegralAlgebra.BodyColumns.Action (Entry)
open IntegralLayers (Factor Coeff raw cleared exponent)
open MultiState (Config Shape Leg)
open Interpolate (prod)
open Panel (total total_congr)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m C s n H p d Q B : ℕ} {hm : 0 < m} {T : Type} {gs : SingleRun.Lists} {w : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m w)


set_option maxHeartbeats 800000 in
theorem roots (G : Config s)
    (fit : ∀ i, (G.factors i).need ≤ (root R).n)
    (small : ∀ i, (G.factors i).x ≤ (root R).n ∧ (G.factors i).y ≤ (root R).n ∧
      (G.factors i).z ≤ (root R).n)
    (arr : Arrays (K R.1)) (h : arr.h = 1) (off : arr.track = false)
    (i : arr.Placed (MultiTensor.diag (K R.1) (G.wires (fun _ => capacity n))))
    (j : arr.Placed (G.tensor (K R.1)))
    (hp : capacity n ≤ Q) (bits : m ≤ 2^B) :
    arr.Computes n d 7 Q Q B ⟨s+4,4,s⟩ i j (initial G (fun _ => root R) fit).formula := by
  have b (leg) (k) := cell_bits R bits (G.factors k) leg
  constructor
  · rw [off]
    exact loaded (U:=G.X) (xs:=xs G) G h i.x j.x (PackedFourier.left G (fun _ => root R)) (pickX G)
      (rows R G .x) hp (capacity_pos n) (b .x)
      (run_left R G (fun k => (small k).1.trans (root R).cap))
  · exact loaded (U:=G.Y) (xs:=ys G) G h i.y j.y (PackedFourier.right G (fun _ => root R)) (pickY G)
      (rows R G .y) hp (capacity_pos n) (b .y)
      (run_right R G (fun k => (small k).2.1.trans (root R).cap))
  · exact loaded (U:=G.Z) (xs:=zs G) G h i.z j.z (PackedFourier.out G (fun _ => root R)) (pickZ G)
      (rows R G .z) hp (capacity_pos n) (b .z)
      (run_out R G (fun k => (small k).2.2.trans (root R).cap))

end
end ThinMatmul.Aspect.Scale
