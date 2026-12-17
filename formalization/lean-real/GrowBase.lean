import GrowForest
import GrowInduct

/-! The construction at ordinary precision and its limiting error. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real
open Rate (ell)
open Fine (left right size pow goal)
open Tail.Toss (κ)
universe u
variable {δ H x y ρ U B b q : ℝ} {K : Type u} [Field K]

open Topology

theorem supply (hd : 0<δ) (hu : δ≤1/4) : Supply.{u} δ :=
  supply_of_induct induct hd hu

theorem ordinary (hd : 0<δ) (hu : δ≤1/4) :
    ∃ H:ℝ, 1≤H ∧ ∀ᶠ y:ℝ in atTop,
      1024≤y ∧ H*(ell y:ℝ)^3 ≤ √y ∧ Window.{u} δ H y y := by
  obtain ⟨H,hH,run⟩ := supply.{u} hd hu
  refine ⟨H,hH,?_⟩
  filter_upwards [run,eventual_budget hd hH,eventually_ge_atTop (1024:ℝ)] with y ok h hy
  have p : 0<y := by linarith
  have le := (div_le_iff₀ (sqrt_pos_of_pos p)).mp h.2.2.2
  have a : H*(ell y:ℝ)^3 ≤ √y := by linarith [sqrt_nonneg y]
  refine ⟨hy,a,ok y hy le_rfl h.2.1 (a.trans ?_)⟩
  nlinarith [sq_sqrt p.le]

theorem margin_limit {u : ℝ → ℝ} (h : Tendsto (fun y => u y/√y) atTop (𝓝 0))
    (C : ℝ) : Tendsto (fun y:ℝ => C*((ell y:ℝ)^3+u y)/√y) atTop (𝓝 0) := by
  have base : Tendsto (fun y:ℝ => (ell y:ℝ)^3/√y) atTop (𝓝 0) := by
    have up := error_in_bits.const_mul 8
    rw [mul_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards with y
      exact div_nonneg (by positivity) (sqrt_nonneg _)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    simpa only [one_mul,mul_one,mul_div_assoc] using drop_ceil hy (le_refl (1:ℝ)) (le_refl (8*1))
  simpa only [mul_div_assoc,add_div,add_zero,mul_zero] using (base.add h).const_mul C

end ThinMatmul.Border.Grow
end
