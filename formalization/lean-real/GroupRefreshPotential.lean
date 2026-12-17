import GroupRefreshScalar

/-! The conditional split probability given the current output is a
potential for every step of the chain. Refresh charges the expected
split mass of two fresh marks and cancels the current conditional
probability. This controls either sign of the exponential tilt. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {t d : ℝ} {i : Fin 3}

def chance (z : Fin 3 → ℝ) (i o : Fin 3) := ∑ j, z j * hit o j i

theorem chance_range (hz : Valid z) (i o : Fin 3) :
    0 ≤ chance z i o ∧ chance z i o ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hz.1 j)
      (by unfold hit;split <;> norm_num))
  refine (Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hz.1 j) ?_)).trans_eq hz.2
  unfold hit
  split <;> norm_num

theorem gain_nn (hz : Valid z) (i : Fin 3) : 0 ≤ targetGain z i :=
  mul_nonneg (mul_nonneg (by norm_num) (hz.1 _)) (hz.1 _)

theorem refresh_mass (z : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j, z j*chance z i j) = targetGain z i/2 := by
  fin_cases i <;> norm_num [chance,Fin.sum_univ_succ,hit,edge,targetGain] <;> ring

def potential (z : Fin 3 → ℝ) (i : Fin 3) (d : ℝ) (o : Fin 3) := 1+d*chance z i o
def rate (z : Fin 3 → ℝ) (i : Fin 3) (d : ℝ) := d*(targetGain z i/2)

theorem refresh_row (hz : Valid z) (ht : 0≤t) (i o : Fin 3) (d : ℝ)
    (ok : 0 ≤ potential z i d o) :
    (∑ j, z j * ((1-t)*potential z i d o + t*potential z i d j + d*t*hit o j i))
      ≤ exp (rate z i d*t)*potential z i d o := by
  have eq : (∑ j, z j * ((1-t)*potential z i d o + t*potential z i d j + d*t*hit o j i))
      = potential z i d o + rate z i d*t := by
    calc
      _ = ∑ j, (z j * ((1-t)*potential z i d o+t) +
          (t*d)*(z j*chance z i j)+(d*t)*(z j*hit o j i)) := by
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        unfold potential
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
          ← Finset.mul_sum,← Finset.mul_sum,hz.2,refresh_mass]
        unfold rate potential chance
        ring
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) ok)
  have h := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg d) (gain_nn hz i))
    ht) (chance_range hz i o).1
  unfold potential rate
  linarith

structure Tilt (z : Fin 3 → ℝ) (i : Fin 3) (d : ℝ) (a : Reward) : Prop where
  small : ∀ o, 1/2 ≤ potential z i d o ∧ potential z i d o ≤ 2
  jump : ∀ t, 0 ≤ t → t ≤ 1/2 → ∀ o j,
    (1-t)*(exp (a o j t false)*potential z i d o) +
    t*(exp (a o j t true)*potential z i d j)
      ≤ (1-t)*potential z i d o + t*potential z i d j + d*t*hit o j i

theorem positive_tilt (hz : Valid z) (i : Fin 3) : Tilt z i 1 (highReward i) := by
  have window (o : Fin 3) : 1 ≤ potential z i 1 o ∧ potential z i 1 o ≤ 2 := by
    unfold potential
    constructor <;> linarith [(chance_range hz i o).1,(chance_range hz i o).2]
  refine ⟨fun o => ⟨by linarith [(window o).1],(window o).2⟩,?_⟩
  intro t ht hu o j
  simpa only [one_mul] using high_step ht hu o j i (window o) (window j)

theorem negative_tilt (hz : Valid z) (i : Fin 3) : Tilt z i (-1/32) (lowReward i) := by
  have window (o : Fin 3) : 1/2 ≤ potential z i (-1/32) o ∧ potential z i (-1/32) o ≤ 2 := by
    unfold potential
    constructor <;> linarith [(chance_range hz i o).1,(chance_range hz i o).2]
  refine ⟨window,?_⟩
  intro t ht hu o j
  linarith only [low_step ht hu o j i (window o).1 (window j).1]

end ThinMatmul.Border.Refresh
