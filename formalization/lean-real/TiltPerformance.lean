import TiltAccount
import TiltOrdinary

/-! The metered bound uses the very same starting size and search
for the coarse error, the sharp coefficient, and the square limit. -/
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
include ready cp ac d paid hd lo hi

theorem meter_uniform :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
      Clocked g fee k ρ x Δ (2 + M*err Δ x) := by
  obtain ⟨R,p,h⟩ := Engine.uniformLog ready cp ac d hd lo hi
  let s := k+3
  have ht : 0 < s := by unfold s;omega
  let m := (s:ℝ)^(2/7:ℝ)
  refine ⟨R*(1+m^2),by positivity,?_⟩
  filter_upwards [(smaller_scale ht).eventually h,(smaller_scale ht).eventually
    (eventually_ge_atTop 2),eventually_ge_atTop 2] with x now big large
  intro Δ pos le
  refine clocked paid (now Δ pos le) ?_ (by linarith)
  have bound : xi (x/s) ≤ m*xi x := scaled_log ht big (by norm_num)
  have sq := pow_le_pow_left₀ (xi_floor big).1 bound 2
  rw [mul_pow] at sq
  unfold err
  linarith only [mul_le_mul_of_nonneg_left sq p.le,mul_nonneg p.le (sq_nonneg (xi x)),
    mul_nonneg p.le (mul_nonneg (sq_nonneg m) (sq_nonneg Δ))]

theorem meter_sharp {ds : ℕ → ℝ} (he : 0 < ε) (pos : ∀ᶠ N in atTop, 0 < ds N)
    (hs : Tendsto ds atTop (𝓝 0))
    (hξ : Tendsto (fun N : ℕ => xi (lg N)/ds N) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, Clocked g fee k ρ (lg N) (ds N)
      (2 + (1/(2*(κ ρ)^2)+ε)*(ds N)^2) := by
  let s := k+3
  have ht : 0 < s := by unfold s;omega
  have grow : Tendsto (fun N => lg N/s) atTop atTop := (smaller_scale ht).comp logSize
  have enough := grow.eventually (eventually_ge_atTop 2)
  have small : Tendsto (fun N : ℕ => xi (lg N/s)/ds N) atTop (𝓝 0) := by
    have up := hξ.const_mul ((s:ℝ)^(2/7:ℝ))
    rw [mul_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [enough,pos] with i large p
      exact div_nonneg (xi_floor large).1 p.le
    · filter_upwards [enough,pos] with i large p
      simp only [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (scaled_log ht large (by norm_num)) p.le
  have q := Engine.sharpLog ready cp ac d hd lo hi he grow pos hs small
  filter_upwards [q,eventually_gt_atTop 0] with N now np
  exact clocked paid now le_rfl (lg_nonneg np)

end ThinMatmul.Cascade.Compile.Guarded.First
