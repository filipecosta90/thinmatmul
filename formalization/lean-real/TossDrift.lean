import TossRefresh

/-! Correct the two credit processes by the potential of the current
output. One refresh replaces the output by a sample of mean-zero
potential, so the drift is quadratic in the reset probability. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail.Toss
open Real
noncomputable section
open Occupancy (duration occupy)
open Gains (A B)
variable {ρ t a x y : ℝ} {ts : List ℝ}

theorem log_bounds : (1:ℝ)/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at a
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem log_pos : (0:ℝ)<log 2 := by linarith [log_bounds]

theorem Legal.duration_bounds (h : Legal ρ t) :
    t ≤ duration t ∧ duration t ≤ 4*t ∧ |duration t-t / log 2| ≤ 4*t^2 := by
  obtain ⟨u,v,w⟩ := clock h.pos h.cap
  rw [duration,le_div_iff₀ log_pos,div_le_iff₀ log_pos,← sub_div,abs_div,abs_of_pos log_pos,
    div_le_iff₀ log_pos,abs_le]
  have p := h.pos.le
  have j := mul_le_mul_of_nonneg_left log_bounds.1 (sq_nonneg t)
  have k := mul_le_mul_of_nonneg_left log_bounds.1 p
  have l := mul_le_mul_of_nonneg_left log_bounds.2 p
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [sq_nonneg t]

def potential (ρ : ℝ) (m : Axis) (b : Mark) := bias ρ b m / log 2

theorem potential_bound (lo : 0≤ρ) (hi : ρ≤1) (m : Axis) (b : Mark) :
    |potential ρ m b| ≤ 2 := by
  rw [potential,abs_div,abs_of_pos log_pos,div_le_iff₀ log_pos]
  linarith [(bias_bound lo hi b m).1,log_bounds.1]

def step (ρ : ℝ) (m : Axis) (t : ℝ) (b : Mark) (d : Draw) :=
  value ρ m (duration t) (gain t b d) + potential ρ m (after b d) - potential ρ m b

theorem Legal.drift (h : Legal ρ t) (m : Axis) (b : Mark) :
    |toss ρ t (step ρ m t b)| ≤ 8*t^2 := by
  have e : toss ρ t (step ρ m t b) =
      (duration t-t/log 2)*bias ρ b m - (duration t * A t (1/2))*loss ρ b m := by
    unfold step potential
    simp only [sub_eq_add_neg,div_eq_inv_mul]
    rw [toss_add,toss_const,toss_add,expected,toss_scale,h.renew]
    simp only [one_div,mul_one]
    ring1
  obtain ⟨p,q⟩ := (rates h.pos h.cap (show Range (1/2) by constructor <;> norm_num)).1
  obtain ⟨a,b'⟩ := bias_bound h.lo h.hi b m
  obtain ⟨l,u,v⟩ := h.duration_bounds
  have tpos := h.pos
  have price : |duration t * A t (1/2)| ≤ 4*t^2 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact (mul_le_mul u q (by linarith) (by positivity)).trans_eq (by ring1)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (duration t * _)]
  exact (add_le_add (mul_le_mul v a (abs_nonneg _) (by positivity))
    (mul_le_mul price b' (abs_nonneg _) (by positivity))).trans_eq (by ring1)

theorem Legal.size (h : Legal ρ t) (m : Axis) (b : Mark) (d : Draw) :
    |value ρ m (duration t) (gain t b d)| ≤ 16*t := by
  obtain ⟨lo,hi,_⟩ := h.duration_bounds
  have nn := h.pos.le.trans lo
  have ctr : 0 ≤ ρ*duration t ∧ ρ*duration t ≤ duration t :=
    ⟨mul_nonneg h.lo nn,mul_le_of_le_one_left nn h.hi⟩
  have pay (i : Mark) :
      0 ≤ reward d.1 t i (mid b d) / log 2 ∧ reward d.1 t i (mid b d) / log 2 ≤ duration t := by
    have same : time t/log 2 = duration t := rfl
    cases i <;> simp only [reward] <;> split_ifs <;> simp only [zero_div,same] <;>
      constructor <;> linarith
  have z : |(gain t b d).z-ρ*duration t| ≤ duration t := by
    rw [abs_le]
    simp only [gain]
    constructor <;> linarith [pay (some false)]
  have prod := mul_le_mul (show |2*ρ-1| ≤ 1 by
      rw [abs_le]; constructor <;> linarith [h.lo,h.hi]) z (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul,abs_le] at prod
  have w : 0 ≤ (gain t b d).x ∧ (gain t b d).x ≤ duration t := pay none
  have k := kappa_range h.lo h.hi
  have p := mul_le_mul_of_nonneg_right k.1 nn
  have q := mul_le_mul_of_nonneg_right k.2 nn
  have u : 0 ≤ κ ρ*(gain t b d).u ∧ κ ρ*(gain t b d).u ≤ duration t := by
    simp only [gain,flag]
    split <;> simp only [zero_mul,one_mul,mul_zero] <;> constructor <;> linarith
  unfold κ at p q
  cases m <;> simp only [value,abs_le] <;> constructor <;> linarith [abs_le.mp z]

end
end ThinMatmul.Border.Tail.Toss
