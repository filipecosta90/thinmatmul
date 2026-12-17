import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Choice of base and passage to the maximal available tensor power. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Filter

theorem scale {b : ℕ} (hb : 2 ≤ b) (Q : ℕ → ℝ → Prop)
    (h : ∀ᶠ d : ℕ in atTop, ∀ L : ℝ, 1 ≤ L → (b:ℝ)^d ≤ L → L < (b:ℝ)^(d+1) → Q d L) :
    ∀ᶠ L : ℝ in atTop, ∃ d : ℕ, Q d L := by
  have bp : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨D, hD⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((b:ℝ)^D)] with L hL
  have one : 1 ≤ L := (one_le_pow₀ bp.le).trans hL
  obtain ⟨d, low, high⟩ := exists_nat_pow_near one bp
  have hd : D ≤ d := by
    by_contra! hd
    exact high.not_ge ((pow_le_pow_right₀ bp.le (Nat.succ_le_of_lt hd)).trans hL)
  exact ⟨d, hD d hd L one low high⟩

theorem large_base {ε : ℝ} (he : 0 < ε) : ∀ᶠ b : ℕ in atTop, 8 ≤ (b:ℝ)^ε := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((8:ℝ)^(ε⁻¹)))] with b hb
  have bound := Real.rpow_le_rpow (by positivity) hb he.le
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8), inv_mul_cancel₀ he.ne', Real.rpow_one] at bound
  exact bound

end ThinMatmul.SectionThree
