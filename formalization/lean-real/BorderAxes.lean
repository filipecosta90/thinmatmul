import BorderIncrement
/-! The coarse schedule may use different reserve lengths on the
three axes. Here both the available and the returned length are H_i;
no relation among the three H_i is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border
open Real
variable {s : ℕ} {S : Series s} {V H : Box} {w : List Bool}
namespace Series

structure Axes (S : Series s) (H : Box) (w : List Bool) : Prop where
  live : w ∈ (S.policy ℚ).paths s
  pos : ∀ i, 0 < H i
  width : ∀ i d, d < s → S.p d ≤ H i
  mass : ∀ i, 32*((s:ℝ)+1) ≤ H i*S.tree.mass i w
  gain : ∀ i z, z <+: w → 32*((s:ℝ)+1) ≤ H i*S.growth i z

def Funded (H V : Box) := ∀ i, H i ^ 2 ≤ V i

namespace Axes
variable (a : S.Axes H w) (fund : Funded H V)

theorem prices (pos : ∀ i, 0 < H i) (fund : Funded H V) (i : Fin 3) : 0 < V i :=
  lt_of_lt_of_le (pow_pos (pos i) _) (fund i)

include a fund

theorem strong (i : Fin 3) (z : List Bool) (h : z <+: w) :
    32*((s:ℝ)+1)*H i ≤ V i*S.growth i z := by
  have price : (H i:ℝ)*H i ≤ V i := by
    rw [← sq]
    exact_mod_cast fund i
  refine (mul_le_mul_of_nonneg_right (a.gain i z h) (Nat.cast_nonneg (H i))).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right price (S.growth_pos z i).le

theorem safe : S.Controlled V H w (1/8) (Grid.perSplit 16 s) := by
  have len := (S.policy ℚ).lengths _ _ a.live
  have fee := Grid.charged s (F:=16) (by decide)
  norm_num [Grid.loss] at fee
  refine ⟨a.live,by norm_num,by norm_num,len.symm ▸ fee,?_,?_,?_,?_⟩
  · intro i
    exact lt_of_lt_of_le (by positivity) (a.mass i)
  · intro i
    rw [len]
    linarith [a.mass i,Nat.cast_nonneg (α:=ℝ) s]
  · intro i
    apply Policy.room_of_min (M:=(H i:ℝ))
    · exact fun z _ => Nat.cast_le.mpr (S.max_width (a.width i) z i)
    intro z hz
    rw [mul_assoc]
    unfold Grid.perSplit
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    change _ ≤ _ * S.growth i z
    push_cast
    linarith only [a.strong fund i z hz,show (0:ℝ) ≤ (s+1:ℝ)*H i by positivity]
  · intro i
    have z := a.strong fund i w (by exact ⟨[],by simp⟩)
    linarith only [z,Nat.cast_nonneg (α:=ℝ) (H i),show 0 ≤ (s:ℝ)*H i by positivity]

theorem delivery (i : Fin 3) : 0 < S.deliver V H H w i :=
  Nat.mul_pos (a.pos i) (Nat.div_pos ((a.safe fund).feasible i).2 ((a.safe fund).positive i))

end Axes
end Series

namespace Grid
theorem coarse {W : ℕ} (p : 0 < W) :
    rounded 1 W ≤ W ∧ (W:ℝ) ≤ 2*(rounded 1 W:ℝ) := by
  refine ⟨(bounds (by decide : 0 < 1) p).2,?_⟩
  have h : (0:ℝ) < W := by exact_mod_cast p
  have e : logb 2 W ≤ (tick 1 W:ℝ)+1 := by
    have t := tick_lower (W:=W) (F:=1) (by decide)
    norm_num at t
    linarith
  have u := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) e
  rw [rpow_logb (by norm_num) (by norm_num) h,rpow_add (by norm_num),
      rpow_natCast,rpow_one] at u
  have eq : rounded 1 W = 2^(tick 1 W) := by
    simp [rounded,size]
    simpa using (Nat.floor_natCast (R:=ℝ) (2^tick 1 W))
  rw [eq]
  push_cast
  linarith

end Grid
end ThinMatmul.Border
