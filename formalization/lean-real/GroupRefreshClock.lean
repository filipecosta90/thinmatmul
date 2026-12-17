import GroupRefreshSecond
import GroupRefreshUnion

/-! The conditional expected reward equals the occupation predictor
minus a term for giving half reward on exchanges. We bound this
deterministically using the step sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 1320000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {ts : List ℝ} {t : ℝ} {r n : ℕ}

def marks (i : Fin 3) : Reward := fun o j => award o j i
def fluctuation (z : Fin 3 → ℝ) (i : Fin 3) := tally (centered z (marks i))
def idealGain (z : Fin 3 → ℝ) (i : Fin 3) (ts : List ℝ) (o : Fin 3) (w : Path) :=
  (2/log 2)*(z (i+1)*occupation (i+2) ts o w + z (i+2)*occupation (i+1) ts o w)

theorem chance_pair (z : Fin 3 → ℝ) (i o : Fin 3) :
    chance z i o = z (i+1)*(if o=i+2 then 1 else 0)+z (i+2)*(if o=i+1 then 1 else 0) := by
  fin_cases i <;> fin_cases o <;> norm_num [chance,Fin.sum_univ_succ,hit,edge]

theorem ideal_cons (z : Fin 3 → ℝ) (i o j : Fin 3) (t : ℝ) (ts : List ℝ)
    (b : Bool) (w : Path) :
    idealGain z i (t::ts) o ((j,b)::w) =
      2*(-logb 2 (1-t))*chance z i o+idealGain z i ts (if b then j else o) w := by
  simp only [idealGain,occupation_cons,chance_pair,logb]
  split_ifs <;> ring

theorem expected_gain (z : Fin 3 → ℝ) (i o : Fin 3) (t : ℝ) :
    localMean z (marks i) o t = (2-t)*(-logb 2 (1-t))*chance z i o := by
  rw [chance,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : edge o j i <;> simp [marks,hit,award,e]
  ring

theorem actual_award (i o j : Fin 3) (ht : 0≤t) (hu : t≤1/2) (b : Bool) :
    0 ≤ marks i o j t b ∧ marks i o j t b ≤ 8*t := by
  have h := half_step ht hu
  unfold marks award
  split_ifs <;> constructor <;> linarith [h.1,h.2]

theorem bias (hz : Valid z) (hr : 2≤r) (q : StepRange r ts) (i o : Fin 3) (w : Path) :
    |rewards i ts o w - idealGain z i ts o w - fluctuation z i ts o w|
      ≤ ts.length*(4*(1/(r:ℝ))^2) := by
  induction ts generalizing o w with
  | nil => simp [rewards,idealGain,fluctuation,tally]
  | cons t ts ih =>
    cases w with
    | nil =>
      simp only [rewards,idealGain,occupation,fluctuation,tally,mul_zero,add_zero,
        sub_zero,abs_zero]
      positivity
    | cons h w =>
      obtain ⟨j,b⟩ := h
      have u := (q.ready hr).head
      have v := half_step u.1 u.2
      have p := chance_range hz i o
      have f := mul_nonneg u.1 (u.1.trans v.1)
      have bound : |-(t*(-logb 2 (1-t))*chance z i o)| ≤ 4*(1/(r:ℝ))^2 := by
        rw [abs_neg,abs_of_nonneg (mul_nonneg f p.1)]
        refine (mul_le_of_le_one_right f p.2).trans ?_
        have e := (q _ List.mem_cons_self).2
        nlinarith [mul_le_mul_of_nonneg_left v.2 u.1,
          pow_le_pow_left₀ u.1 e 2]
      have h := ih (fun _ h => q _ (List.mem_cons_of_mem _ h)) (if b then j else o) w
      rw [ideal_cons,List.length_cons]
      change |award o j i t b+rewards i ts (if b then j else o) w - _ -
        (award o j i t b-localMean z (marks i) o t + fluctuation z i ts (if b then j else o) w)| ≤ _
      rw [expected_gain]
      push_cast
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
        (abs_le.mp bound).1,(abs_le.mp bound).2]

theorem fluctuation_failure (hz : Valid z) (hr : 2≤r) (q : StepRange r ts) (i o : Fin 3) :
    expect z ts (fun w => flag (1 < |fluctuation z i ts o w|))
      ≤ ts.length*(8*(1/(r:ℝ)))^2 := by
  have ready := q.ready hr
  have bound : ∀ t ∈ ts, ∀ o j b,
      0 ≤ marks i o j t b ∧ marks i o j t b ≤ 8*(1/(r:ℝ)) := by
    intro t h o j b
    have a := ready t h
    have f := actual_award i o j a.1 a.2 b
    exact ⟨f.1,f.2.trans (mul_le_mul_of_nonneg_left (q t h).2 (by norm_num))⟩
  have p := centered_second hz ready bound o 0
  simp only [zero_add,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at p
  refine le_trans (expect_mono hz ready ?_) p
  intro w _
  change flag (1 < |fluctuation z i ts o w|) ≤ (fluctuation z i ts o w)^2
  unfold flag
  split
  · next h =>
    simpa using pow_le_pow_left₀ (by norm_num) h.le 2
  exact sq_nonneg _

end ThinMatmul.Border.Refresh
