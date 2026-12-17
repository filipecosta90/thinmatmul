import SectionThreePoissonCounts

/-! The clock has variance T. Outside [T/2,2T] its squared deviation is
at least T²/4, so the central range keeps at least half of its mass. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ThinMatmul.Border.Refresh.Poisson
open Real Finset
noncomputable section
variable {T : ℝ}

private theorem first_moment (T : ℝ) :
    HasSum (fun m : ℕ => (m:ℝ) * pmf T m) T := by
  rw [← hasSum_nat_add_iff' 1]
  simpa only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_succ,step,mul_one]
    using (normalized T).mul_left T

private theorem factorial_moment (T : ℝ) :
    HasSum (fun m : ℕ => ((m:ℝ)-1) * ((m:ℝ) * pmf T m)) (T*T) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero,Nat.cast_succ,step,
    add_sub_cancel_right]
  exact ((first_moment T).mul_left T).congr_fun fun _ => by ring

private theorem variance (T : ℝ) :
    HasSum (fun m : ℕ => ((m:ℝ)-T)^2 * pmf T m) T := by
  have h := ((factorial_moment T).add ((first_moment T).mul_left (1-2*T))).add
    ((normalized T).mul_left (T^2))
  rw [show T*T+(1-2*T)*T+T^2*1 = T by ring] at h
  exact h.congr_fun fun _ => by ring

theorem typical_mass (ht : 100 ≤ T) :
    (1:ℝ)/2 ≤ ∑ m ∈ range (⌊2*T⌋₊+1) with T ≤ 2*((m:ℕ):ℝ), pmf T m := by
  let D := (range (⌊2*T⌋₊+1)).filter (fun m : ℕ => T ≤ 2*(m:ℝ))
  have tp : 0 < T := by linarith
  have h := ((variance T).mul_left 4).sub ((normalized T).mul_left (T^2))
  have outside (m : ℕ) (hm : m ∉ D) : T^2 ≤ 4*((m:ℝ)-T)^2 := by
    by_cases small : T ≤ 2*(m:ℝ)
    · have big : 2*T < (m:ℝ) := lt_of_not_ge fun p =>
        hm (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor p)),small⟩)
      nlinarith only [mul_nonneg (show 0 ≤ 2*((m:ℝ)-T)-T by linarith)
        (show 0 ≤ 2*((m:ℝ)-T)+T by linarith)]
    · nlinarith only [mul_nonneg (show 0 ≤ 2*(T-(m:ℝ))-T by linarith)
        (show 0 ≤ 2*(T-(m:ℝ))+T by linarith)]
  have upper := h.summable.sum_le_tsum D (fun m hm =>
    sub_nonneg.mpr (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (outside m hm) (positive tp.le m)))
  rw [h.tsum_eq,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at upper
  have nonneg : 0 ≤ ∑ m ∈ D, ((m:ℝ)-T)^2 * pmf T m :=
    sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (positive tp.le m)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
  change T^2 * (1/2) ≤ T^2 * ∑ m ∈ D, pmf T m
  linarith only [upper,nonneg,mul_le_mul_of_nonneg_left ht tp.le,tp]

end
end ThinMatmul.Border.Refresh.Poisson
