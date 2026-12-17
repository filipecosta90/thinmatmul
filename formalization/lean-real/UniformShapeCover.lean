import UniformShapeOrder
/-! Integer dimensions determine the finite search, full tape and
all checks of template dimensions. The rate covers all three loops. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open Real Filter WordRAM Straight
variable {C h W k t d e f n w : ℕ} {M q z : ℝ} {P : ParserCharge} {T : Tariff}

/-- Numerical bill for selecting the three roots. The time and address
bounds are retained for any later program of this rate or less. -/
structure Cover (C k W d e f : ℕ) (z : ℝ) : Prop where
  roots : Roots (k+3) d e f z
  peak : ∀ j ∈ [d,e,f], (seek j (k+3) j 0).peak < W
  total : ∀ L : ℕ, (L:ℝ) ≤ intRate C k*z →
      rootTime d e f (k+3) + L + 1024*(d*f) < W ∧
      ((rootTime d e f (k+3) + L:ℕ):ℝ) ≤ fullRate C k*z

theorem cover (b : Roots (k+3) d e f z) (area : ((d*f:ℕ):ℝ) ≤ z)
    (limit : ((envelope C k:ℝ)+1024)*z < W) : Cover C k W d e f z := by
  have nz : 0≤z := (Nat.cast_nonneg _).trans area
  refine ⟨b,?_,?_⟩
  · intro j hj
    apply Nat.cast_lt (α:=ℝ) |>.mp
    refine (b.peak j hj).trans_lt (lt_of_le_of_lt ?_ limit)
    apply mul_le_mul_of_nonneg_right _ nz
    exact le_trans (Nat.cast_le.mpr (show 2^(k+3) ≤ envelope C k from Nat.le_add_left ..)) (le_add_of_nonneg_right (by norm_num))
  intro L le
  have time : ((rootTime d e f (k+3)+L:ℕ):ℝ) ≤ fullRate C k*z := by
    rw [fullRate,Nat.cast_add,Nat.cast_add,add_mul,add_comm]
    exact add_le_add le b.price
  refine ⟨addresses time area ?_,time⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right ..)) _) nz) limit

theorem Room.charge (r : Room P T C w n M) (le : k ≤ envelope C (power P T)) :
    ((k:ℝ)+1024)*(2:ℝ)^(error M (logb 2 n)*logb 2 n) < ((2^(w*cut 1 n):ℕ):ℝ) := by
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_left
    (Nat.cast_le.mpr le) _) (by positivity)) r.limit

theorem intRate_le (C k : ℕ) : intRate C k ≤ envelope C k :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem rate_le (C k : ℕ) : rate C k ≤ envelope C k :=
  (Nat.le_add_right ..).trans (intRate_le C k)

theorem paid_cover {A B x u : ℝ}
    (bill : Paid P T A (logb 2 e/x) B x u) (hx : 0<x) (he : 0<e)
    (limit : ((envelope C (power P T):ℝ)+1024)*(2:ℝ)^(u*x) < W) :
    Cover C (power P T) W (side (A*x)) e (side (B*x)) ((2:ℝ)^(u*x)) := by
  have ht : 0 < power P T+3 := by omega
  have b := roots bill
  rw [middle he hx] at b
  obtain ⟨df,_⟩ := Field.volume (side_pos _) (side_pos _) (side_pos _) ht bill.1
    (scale_le ht A _) (scale_le ht B _) bill.2.1
  exact cover b df limit

end ThinMatmul.Aspect.Mesh.Transition
