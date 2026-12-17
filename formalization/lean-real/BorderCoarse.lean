import BorderAxes
/-! The width used in a coarse group depends on the axis. Direct
comparison of the rounded integer lengths with their ideal values
gives an absolute two-bit error, including the last floor. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border
open Real
variable {s : ℕ} {S : Series s} {V H : Box} {w : List Bool}

private theorem rough_ratio {R Y D h N : ℝ} (hp : 0 < h) (dp : 0 ≤ D)
    (l : (1-1/8)^2* (h*Y) ≤ N*D)
    (u : N*D ≤ h*Y) (lo : (1-1/8)*(h*R) ≤ N) (hi : N ≤ (1+1/8)*(h*R))
    {Z : ℝ} (_zp : 0 ≤ Z) (a : Z ≤ D) (b : D ≤ 2*Z) (rp : 0 < R) :
    Y ≤ 4*(R*Z) ∧ R*Z ≤ 4*Y := by
  have one := mul_le_mul_of_nonneg_right hi dp
  have two := mul_le_mul_of_nonneg_left b (show 0 ≤ (1+1/8)*(h*R) by positivity)
  have three := mul_le_mul_of_nonneg_right lo dp
  have four := mul_le_mul_of_nonneg_left a (show 0 ≤ (1-1/8)*(h*R) by positivity)
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [one,two,three,four,l,u,show 0 ≤ h*R*Z by positivity]

private theorem compare_four {x y : ℝ} (xpos : 0 < x) (ypos : 0 < y) (a : x ≤ 4*y) :
    logb 2 x ≤ 2 + logb 2 y := by
  have e : logb 2 4 = 2 := by
    unfold logb
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,div_eq_iff (by linarith [binary_floor])]
    norm_num
  have r := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) xpos a
  rw [logb_mul (by norm_num) ypos.ne',e] at r
  exact r

namespace Series
def coarse (S : Series s) (V H : Box) (w : List Bool) : Box :=
  fun i => Grid.rounded 1 (S.deliver V H H w i)

namespace Axes
variable (a : S.Axes H w) (fund : Funded H V)
include a fund

theorem factor (i : Fin 3) :
    (V i:ℝ)*S.growth i w ≤ 4*(S.tree.mass i w*S.coarse V H w i) ∧
    S.tree.mass i w*S.coarse V H w i ≤ 4*((V i:ℝ)*S.growth i w) := by
  have e := a.safe fund
  obtain ⟨l,u⟩ := e.quotients H i
  obtain ⟨lo,hi⟩ := e.assigned i
  obtain ⟨x,y⟩ := Grid.coarse (a.delivery fund i)
  have hp : (0:ℝ) < H i := by exact_mod_cast a.pos i
  have rp := pos_of_mul_pos_right (e.mass i) hp.le
  rw [mul_assoc (H i:ℝ)] at l u
  exact rough_ratio hp (Nat.cast_nonneg _) l u lo hi (Nat.cast_nonneg _) (Nat.cast_le.mpr x) y rp

theorem pos_out (i : Fin 3) : 0 < S.coarse V H w i := by
  have pos : (0:ℝ) < V i := by exact_mod_cast prices a.pos fund i
  have k := (mul_pos pos (S.growth_pos w i)).trans_le (a.factor fund i).1
  exact Nat.cast_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right k (by norm_num))
    (S.tree.unit i w).1)

theorem increment (i : Fin 3) :
    |logb 2 (S.coarse V H w i) - logb 2 (V i) - S.score w i| ≤ 2 := by
  have e := a.safe fund
  have pos : (0:ℝ) < V i := by exact_mod_cast prices a.pos fund i
  have hp : (0:ℝ) < H i := by exact_mod_cast a.pos i
  have rp := pos_of_mul_pos_right (e.mass i) hp.le
  have zp : (0:ℝ) < S.coarse V H w i := by exact_mod_cast a.pos_out fund i
  have ap := S.growth_pos w i
  have l := compare_four (mul_pos pos ap) (mul_pos rp zp) (a.factor fund i).1
  have u := compare_four (mul_pos rp zp) (mul_pos pos ap) (a.factor fund i).2
  rw [logb_mul pos.ne' ap.ne',logb_mul rp.ne' zp.ne'] at l u
  unfold score
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Axes
end Series
end ThinMatmul.Border
