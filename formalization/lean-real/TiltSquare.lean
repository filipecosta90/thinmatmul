import TiltPerformance

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L B m r t a b K : ℕ}

open WordRAM Topology SharpBoundary
variable {g : Engine t L} {k : ℕ} {fee : ℕ → ℕ → ℕ → ℕ} {η ε : ℝ}
    (ready : g.Ready C D) (cp : 1 ≤ C) (ac : slack L+42 ≤ C) (d : 0 ≤ D)
    (paid : Affordable fee k)
    (hd : 0 < (1/(t:ℝ))) (lo : (1/(t:ℝ)) ≤ ρ) (hi : ρ ≤ 1-(1/(t:ℝ)))
include ready cp ac d paid

theorem meter_square {es : ℕ → ℝ} (half : (1/(t:ℝ)) ≤ 1/2)
    (smallη : 0 < η) (bigη : η < 1) (pos : ∀ᶠ i in atTop, 0 < es i)
    (he : Tendsto es atTop (𝓝 0))
    (hξ : Tendsto (fun i => xi (lg i)^2/es i) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, Clocked g fee k (1/2) (lg N) (gap (1-η) (es N)) (2+es N) := by
  let s := k+3
  have ht : 0 < s := by unfold s;omega
  have grow : Tendsto (fun N => lg N/s) atTop atTop := (smaller_scale ht).comp logSize
  have enough := grow.eventually (eventually_ge_atTop 2)
  have small : Tendsto (fun N : ℕ => xi (lg N/s)^2/es N) atTop (𝓝 0) := by
    have up := hξ.const_mul (((s:ℝ)^(2/7:ℝ))^2)
    rw [mul_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [pos] with i p
      exact div_nonneg (sq_nonneg _) p.le
    · filter_upwards [enough,pos] with i large p
      simp only [← mul_div_assoc,← mul_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (xi_floor large).1 (scaled_log ht large (by norm_num)) _) p.le
  have q := Engine.squareLog ready cp ac d half smallη bigη grow pos he small
  filter_upwards [q,eventually_gt_atTop 0] with N now np
  exact clocked paid now le_rfl (lg_nonneg np)

end ThinMatmul.Cascade.Compile.Guarded.First
