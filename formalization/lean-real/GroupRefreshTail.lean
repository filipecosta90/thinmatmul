import GroupRefreshPotential

/-! Exponential moment and deviation inequality, for any entrance mark.
In particular, tails apply after conditioning on an arbitrary prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {t d : ℝ} {i : Fin 3} {ts : List ℝ} {a : Reward}

open scoped Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]
theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag,h]
theorem flag_nn (P : Prop) : 0≤flag P := by unfold flag;split <;> norm_num

theorem expect_flag_nonneg (hz : Valid z) (ht : Ready ts) (P : Path → Prop) :
    0≤expect z ts (fun w => flag (P w)) := by
  exact (expect_const hz ts 0).symm.le.trans (expect_mono hz ht (fun w _ => flag_nn (P w)))

theorem Tilt.moment (q : Tilt z i d a) (hz : Valid z) (ht : Ready ts) (o : Fin 3) :
    expect z ts (fun w => exp (tally a ts o w))
      ≤ 2*exp (rate z i d*ts.sum)*potential z i d o := by
  induction ts generalizing o with
  | nil =>
    simp only [expect_nil,tally,List.sum_nil,mul_zero,exp_zero,mul_one]
    linarith [(q.small o).1]
  | cons t ts ih =>
    have e := ht.head
    let k := 2*exp (rate z i d*ts.sum)
    have kp : 0<k := by unfold k;positivity
    rw [expect_cons,List.sum_cons,mul_add,exp_add]
    calc
      _ ≤ ∑ j, z j*(k*((1-t)*(exp (a o j t false)*potential z i d o)+
                       t*(exp (a o j t true)*potential z i d j))) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hz.1 j)
        change (1-t)*expect z ts (fun w => exp (a o j t false+tally a ts o w))+
          t*expect z ts (fun w => exp (a o j t true+tally a ts j w)) ≤ _
        simp only [exp_add]
        rw [expect_mul z ts _ (fun w => exp (tally a ts o w)),
          expect_mul z ts _ (fun w => exp (tally a ts j w))]
        refine (add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ih ht.tail o) (exp_pos _).le) (by linarith [e.2]))
          (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ih ht.tail j) (exp_pos _).le) e.1)).trans_eq ?_
        unfold k
        ring
      _ ≤ k*(∑ j, z j * ((1-t)*potential z i d o+t*potential z i d j+d*t*hit o j i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        rw [mul_left_comm k (z j)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (q.jump t e.1 e.2 o j) kp.le) (hz.1 j)
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (refresh_row hz e.1 i o d
          (by linarith [(q.small o).1])) kp.le).trans_eq ?_
        unfold k
        ring

theorem Tilt.tail (q : Tilt z i d a) (hz : Valid z) (ht : Ready ts) (o : Fin 3)
    (u : ℝ) (P : Path → Prop)
    (bad : ∀ w : Path, w.length=ts.length → P w → rate z i d*ts.sum+u ≤ tally a ts o w) :
    expect z ts (fun w => flag (P w)) ≤ 4*exp (-u) := by
  apply le_of_mul_le_mul_left _ (exp_pos (rate z i d*ts.sum+u))
  rw [← expect_mul]
  have cap := q.moment hz ht o
  have r := mul_le_mul_of_nonneg_left (q.small o).2
    (by positivity : 0≤2*exp (rate z i d*ts.sum))
  refine (expect_mono hz ht ?_).trans (cap.trans (r.trans_eq ?_))
  · intro w hw
    by_cases p : P w
    · rw [flag_true p,mul_one]
      exact exp_le_exp.mpr (bad _ hw p)
    rw [flag_false p,mul_zero]
    exact (exp_pos _).le
  rw [exp_add,exp_neg]
  field_simp
  ring

theorem tally_high (i : Fin 3) (ts : List ℝ) (o : Fin 3) (w : Path) :
    tally (highReward i) ts o w = (rewards i ts o w+swaps i ts o w)/64 := by
  induction ts generalizing o w with
  | nil => simp [tally,rewards,swaps]
  | cons t ts ih =>
    cases w with
    | nil => simp [tally,rewards,swaps]
    | cons h w =>
      rw [tally,ih]
      simp only [highReward,rewards,swaps,tally]
      ring

theorem tally_low (i : Fin 3) (ts : List ℝ) (o : Fin 3) (w : Path) :
    tally (lowReward i) ts o w = -(rewards i ts o w/8) := by
  induction ts generalizing o w with
  | nil => simp [tally,rewards]
  | cons t ts ih =>
    cases w with
    | nil => simp [tally,rewards]
    | cons h w =>
      rw [tally,ih]
      simp only [lowReward,rewards,tally]
      ring

end ThinMatmul.Border.Refresh
