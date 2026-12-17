import TossDrift

/-! A reset is the only way the potential can change. The residual
width process uses zero potential, hence has bounded variance budget
on the whole fine mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail.Toss
open Real
noncomputable section
open Occupancy (duration occupy)
open Gains (A B)
variable {ρ t a x y : ℝ} {ts : List ℝ}

def refresh (d : Draw) : ℝ := if d.2.1 || d.2.2 then 1 else 0

def weight (m : Axis) : ℝ := if m = .residual then 0 else 1

theorem Legal.refresh (h : Legal ρ t) : toss ρ t refresh = t := by
  have den : 2-t ≠ 0 := by linarith [h.cap]
  simp [toss,mix,Toss.refresh,A,B]
  field_simp
  ring

theorem Legal.shift (h : Legal ρ t) (m : Axis) (b : Mark) (d : Draw) :
    |potential ρ m (after b d)-potential ρ m b| ≤ 4 ∧
    (potential ρ m (after b d)-potential ρ m b)^2 ≤ 16 * weight m * Toss.refresh d := by
  have u := (abs_sub _ _).trans (add_le_add (potential_bound h.lo h.hi m (after b d))
    (potential_bound h.lo h.hi m b))
  refine ⟨by linarith,?_⟩
  by_cases r : m = .residual
  · subst m
    simp [potential,bias,weight]
  rw [weight,ite_eq_right r,mul_one,Toss.refresh]
  split
  · have e := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at e
    linarith
  · next hd =>
    simp only [Bool.or_eq_true,not_or] at hd
    simp only [after,mid,hd.1,hd.2]
    norm_num

theorem Legal.jump (h : Legal ρ t) (m : Axis) (b : Mark) (d : Draw) :
    |step ρ m t b d| ≤ 12 ∧
      step ρ m t b d ^ 2 ≤ 512*t^2 + 32 * weight m * Toss.refresh d := by
  obtain ⟨s,q⟩ := h.shift m b d
  have u := h.size m b d
  unfold step
  rw [add_sub_assoc]
  have v := pow_le_pow_left₀ (abs_nonneg _) u 2
  rw [sq_abs] at v
  constructor
  · exact (abs_add_le ..).trans (by linarith [h.cap])
  · linarith only [v,q,sq_nonneg (value ρ m (duration t) (gain t b d) -
      (potential ρ m (after b d)-potential ρ m b))]

theorem Legal.square (h : Legal ρ t) (m : Axis) (b : Mark) :
    toss ρ t (fun d => step ρ m t b d ^ 2) ≤ 512*t^2 + 32*weight m*t := by
  apply (h.mono (fun d => (h.jump m b d).2)).trans_eq
  rw [toss_add,toss_const,toss_scale,h.refresh]

theorem Legal.exponential (h : Legal ρ t) (ha : |a| ≤ 1/16) (m : Axis) (b : Mark) :
    toss ρ t (fun d => Real.exp (a*step ρ m t b d)) ≤
      Real.exp (3*t^2+32*a^2*weight m*duration t) := by
  let g := step ρ m t b
  have cmp (d : Draw) : Real.exp (a*g d) ≤ 1 + a*g d + a^2*g d^2 := by
    have p : |a*g d| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ha (h.jump m b d).1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have u := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le p)).2
    linarith only [u]
  refine (h.mono cmp).trans ?_
  rw [toss_add,toss_add,toss_const,toss_scale,toss_scale]
  have drift := mul_le_mul ha (h.drift m b) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at drift
  have second := mul_le_mul_of_nonneg_left (h.square m b) (sq_nonneg a)
  have q := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at q
  have good : 0 ≤ weight m := by unfold weight; split <;> norm_num
  have small := mul_le_mul_of_nonneg_right q (sq_nonneg t)
  have dur := mul_le_mul_of_nonneg_left h.duration_bounds.1 (mul_nonneg (sq_nonneg a) good)
  apply le_trans _ (Real.add_one_le_exp _)
  unfold g
  linarith only [(abs_le.mp drift).2,second,small,dur,sq_nonneg t]

end
end ThinMatmul.Border.Tail.Toss
