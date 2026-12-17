import GroupRefreshPredict
import GroupRefreshSchedule

/-! From occupation estimates to a good fixed sequence of marks.
We keep a spare factor 2^ℓ in the final probability. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
open scoped Classical
variable {z : Fin 3 → ℝ} {ts : List ℝ} {r n ℓ : ℕ} {C : ℝ}

theorem exponent_step (hl : 1≤ℓ) (a : ℝ) :
    (2:ℝ)^(-(a*(ℓ:ℝ)))+(2:ℝ)^(-(a*(ℓ:ℝ))) ≤ (2:ℝ)^(-((a-1)*(ℓ:ℝ))) := by
  have el : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
  rw [← two_mul]
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : 1+ -(a*(ℓ:ℝ)) ≤ -((a-1)*(ℓ:ℝ)))
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one] at h
  exact h

theorem on_target_mass (hz : Valid z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (hn : n≤2^ℓ) (len : ts.length=n*r) (q : StepRange r ts)
    (mass : (2:ℝ)^(-(16*(ℓ:ℝ))) ≤ ∑ o, z o * expect z ts (onTime z n ts o)) :
    (2:ℝ)^(-(18*(ℓ:ℝ))) ≤ ∑ o, z o * expect z ts (onTarget z 4096 n ts o) := by
  have ready := q.ready (refresh_large hl hr hn).1
  have h (o : Fin 3) : expect z ts (onTime z n ts o) ≤
      expect z ts (onTarget z 4096 n ts o)+(2:ℝ)^(-(17*(ℓ:ℝ))) := by
    refine le_trans ?_ (add_le_add (le_refl _) (quiet_failure hz hl hr hn len q o))
    rw [← expect_add]
    apply expect_mono hz ready
    intro w _
    unfold onTime onTarget
    split
    · next e =>
      by_cases b : Quiet z ts o w
      · rw [ite_eq_left (timed_prediction hz hl hr hn len q o w e b)]
        exact le_add_of_nonneg_right (flag_nn _)
      rw [flag_true b]
      split <;> norm_num
    exact add_nonneg (by split <;> norm_num) (flag_nn _)
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (h j) (hz.1 j))
  simp only [mul_add,Finset.sum_add_distrib] at t
  rw [← Finset.sum_mul,hz.2,one_mul] at t
  have e := exponent_step (by omega : 1≤ℓ) 17
  norm_num at e
  have le : (2:ℝ)^(-(18*(ℓ:ℝ))) ≤ (2:ℝ)^(-(17*(ℓ:ℝ))) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) ℓ])
  exact le.trans (le_of_add_le_add_right (e.trans (mass.trans t)))

theorem schedule_strong (hz : Valid z) (hr : 2 ≤ r) (hl : 1≤ℓ)
    (groups : List ℕ) (hn : groups.sum ≤ 2^ℓ) (len : ts.length=groups.sum*r)
    (q : StepRange r ts)
    (mass : (2:ℝ)^(-(18*(ℓ:ℝ))) ≤ ∑ o, z o * expect z ts (onTarget z C groups.sum ts o)) :
    ∃ (o : Fin 3) (ys : List (Fin 3)), ys.length=ts.length ∧
       (2:ℝ)^(-(19*(ℓ:ℝ))) ≤ goodMass z (max C 4096) r ℓ groups o (ts.zip ys) := by
  obtain ⟨o,ys,len',w⟩ := winner_to_fixed hz (q.ready hr) C ℓ groups len
  refine ⟨o,ys,len',le_trans ?_ w⟩
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left
    (retain_groups hz hr hl hn q C j) (hz.1 j))
  simp only [mul_add,Finset.sum_add_distrib] at t
  rw [← Finset.sum_mul,hz.2,one_mul] at t
  have e := exponent_step hl 19
  norm_num at e
  exact le_of_add_le_add_right (e.trans (mass.trans t))

theorem from_occupation (hz : Valid z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (groups : List ℕ) (hn : groups.sum≤2^ℓ) (len : ts.length=groups.sum*r)
    (q : StepRange r ts)
    (mass : (2:ℝ)^(-(16*(ℓ:ℝ))) ≤ ∑ o, z o * expect z ts (onTime z groups.sum ts o)) :
    ∃ (o : Fin 3) (ys : List (Fin 3)), ys.length=ts.length ∧
       (2:ℝ)^(-(19*(ℓ:ℝ))) ≤ goodMass z 4096 r ℓ groups o (ts.zip ys) := by
  simpa only [max_self] using schedule_strong hz (refresh_large hl hr hn).1 (by omega : 1≤ℓ)
    groups hn len q (on_target_mass hz hl hr hn len q mass)

end ThinMatmul.Border.Refresh
