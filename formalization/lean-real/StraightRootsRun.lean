import StraightRootsEntry
/-! Run the mixed transform on each of the three legs. -/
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

variable (G : Config s)
def pickX (t : G.Point) (x : Fin s → ℕ) : G.X := (t.1,t.2.1,t.2.2.2,x)
abbrev xs := MultiState.schedule G.copies G.xy G.zx (Shape.x ∘ G.factors)
theorem run_left (small : ∀ i, (G.factors i).x ≤ capacity n) (v : G.X → K R.1)
    (u : Slot G.Point s (capacity n)) :
    Layer.run (raw (program R.1 G.Point (rows R G .x) (List.finRange s))) (load (xs G) (pickX G) v) u =
      total (xs G) (fun y => v y * PackedFourier.left G (fun _ => root R) y (wire G u)) := by
  let hit := fun (t : G.Point) (y : G.X) =>
    y.1 = t.1 ∧ y.2.1 = t.2.1 ∧ y.2.2.1 = t.2.2.2
  have fit : ∀ y ∈ xs G, ∀ i, y.2.2.2 i < capacity n := fun y hy i =>
    ((MultiState.scheduled.mp hy) i).trans_le (small i)
  rw [apply_transform R.1 _ _ (MultiState.schedule_nd ..) _ hit
    (fun y => y.2.2.2) (capacity_pos n) (by simp [hit,pickX,Prod.ext_iff,eq_comm,and_assoc]) fit]
  apply total_congr
  intro y hy
  rw [rows_eq R G .x (capacity_pos n) _ _ (fit y hy)]
  rfl

theorem run_right (small : ∀ i, (G.factors i).y ≤ capacity n) (v : G.Y → K R.1)
    (u : Slot G.Point s (capacity n)) :
    Layer.run (raw (program R.1 G.Point (rows R G .y) (List.finRange s))) (load (ys G) (pickY G) v) u =
      total (ys G) (fun y => v y * PackedFourier.right G (fun _ => root R) y (wire G u)) := by
  let hit := fun (t : G.Point) (y : G.Y) =>
    y.1 = t.1 ∧ y.2.1 = t.2.2.1 ∧ y.2.2.1 = t.2.1
  have fit : ∀ y ∈ ys G, ∀ i, y.2.2.2 i < capacity n := fun y hy i =>
    ((MultiState.scheduled.mp hy) i).trans_le (small i)
  rw [apply_transform R.1 _ _ (MultiState.schedule_nd ..) _ hit
    (fun y => y.2.2.2) (capacity_pos n) (by simp [hit,pickY,Prod.ext_iff,eq_comm,and_assoc]) fit]
  apply total_congr
  intro y hy
  rw [rows_eq R G .y (capacity_pos n) _ _ (fit y hy)]
  rfl

theorem run_out (small : ∀ i, (G.factors i).z ≤ capacity n) (v : G.Z → K R.1)
    (u : Slot G.Point s (capacity n)) :
    Layer.run (raw (program R.1 G.Point (rows R G .z) (List.finRange s))) (load (zs G) (pickZ G) v) u =
      total (zs G) (fun z => v z * PackedFourier.out G (fun _ => root R) z (wire G u)) := by
  let hit := fun (t : G.Point) (z : G.Z) =>
    z.1 = t.1 ∧ z.2.1 = t.2.2.2 ∧ z.2.2.1 = t.2.2.1
  have fit : ∀ z ∈ zs G, ∀ i, z.2.2.2 i < capacity n := fun z hz i =>
    ((MultiState.scheduled.mp hz) i).trans_le (small i)
  rw [apply_transform R.1 _ _ (MultiState.schedule_nd ..) _ hit
    (fun z => z.2.2.2) (capacity_pos n) (by simp [hit,pickZ,Prod.ext_iff,eq_comm,and_assoc]) fit]
  apply total_congr
  intro z hz
  rw [rows_eq R G .z (capacity_pos n) _ _ (fit z hz)]
  rfl


end
end ThinMatmul.Aspect.Scale
