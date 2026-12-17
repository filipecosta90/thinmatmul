import GroupRefreshWinner

/-! The fixed schedule inherits every group and prefix requirement.
Only the positive mass of the event for the final three gains is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
open scoped Classical
variable {z : Fin 3 → ℝ} {ts : List ℝ} {C : ℝ} {r n ℓ : ℕ}

theorem retain_groups (hz : Valid z) (hr : 2 ≤ r) (hl : 1≤ℓ)
    (hn : n ≤ 2^ℓ) (q : StepRange r ts) (C : ℝ) (o : Fin 3) :
    expect z ts (onTarget z C n ts o) ≤
      expect z ts (fun w => flag (Winner z C r ℓ n ts o w)) + (2:ℝ)^(-(19*(ℓ:ℝ))) := by
  have f := uniform_failure hz (le_max_right C 4096) hr hl hn q o
  refine le_trans ?_ (add_le_add (le_refl _) f)
  rw [← expect_add]
  apply expect_mono hz (q.ready hr)
  intro w _
  unfold onTarget
  split
  · next h =>
    by_cases good : Uniform z (max C 4096) r ℓ n ts o w
    · rw [flag_true (show Winner z C r ℓ n ts o w from ⟨h,good⟩)]
      exact le_add_of_nonneg_right (flag_nn _)
    rw [flag_true good]
    exact le_add_of_nonneg_left (flag_nn _)
  exact add_nonneg (flag_nn _) (flag_nn _)

theorem exponent_room (hl : 1≤ℓ) :
    (2:ℝ)^(-(20*(ℓ:ℝ))) + (2:ℝ)^(-(19*(ℓ:ℝ))) ≤ (2:ℝ)^(-(18*(ℓ:ℝ))) := by
  have el : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
  have e : (2:ℝ)^(-(20*(ℓ:ℝ))) ≤ (2:ℝ)^(-(19*(ℓ:ℝ))) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine (add_le_add e (le_refl _)).trans ?_
  rw [← two_mul]
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : 1+ -(19*(ℓ:ℝ)) ≤ -(18*(ℓ:ℝ)))
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one] at h
  exact h

theorem schedule (hz : Valid z) (hr : 2 ≤ r) (hl : 1≤ℓ)
    (groups : List ℕ) (hn : groups.sum ≤ 2^ℓ) (len : ts.length=groups.sum*r)
    (q : StepRange r ts)
    (mass : (2:ℝ)^(-(18*(ℓ:ℝ))) ≤ ∑ o, z o * expect z ts (onTarget z C groups.sum ts o)) :
    ∃ (o : Fin 3) (ys : List (Fin 3)), ys.length=ts.length ∧
       (2:ℝ)^(-(20*(ℓ:ℝ))) ≤ goodMass z (max C 4096) r ℓ groups o (ts.zip ys) := by
  obtain ⟨o,ys,len',w⟩ := winner_to_fixed hz (q.ready hr) C ℓ groups len
  refine ⟨o,ys,len',le_trans ?_ w⟩
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left
    (retain_groups hz hr hl hn q C j) (hz.1 j))
  simp only [mul_add,Finset.sum_add_distrib] at t
  rw [← Finset.sum_mul,hz.2,one_mul] at t
  exact le_of_add_le_add_right ((exponent_room hl).trans (mass.trans t))

end ThinMatmul.Border.Refresh
