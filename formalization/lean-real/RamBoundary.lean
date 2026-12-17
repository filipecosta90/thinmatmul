import RamScaled
import TiltBoundary

/-! For a fixed tensor power the relative change in the logarithmic
error is bounded, so the sharp quadratic coefficient survives. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


open Filter Topology SharpBoundary

theorem smaller_scale (ht : 0 < t) :
    Tendsto (fun x : ℝ => x/t) atTop atTop := by
  refine tendsto_atTop.2 (fun a => ?_)
  filter_upwards [eventually_ge_atTop (a*t)] with x hx
  exact (le_div_iff₀ (by positivity)).mpr hx

theorem scaled_log (ht : 0 < t) (hx : 2 ≤ x/t) (hp : 0 ≤ y) :
    (logb 2 (x/t)/(x/t))^y ≤ (t:ℝ)^y * (logb 2 x/x)^y := by
  have tp : 0 < (t:ℝ) := by positivity
  have up : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have xl : 1 ≤ x/t := by linarith
  have xp : 1 ≤ x := by linarith [(le_div_iff₀ tp).mp xl]
  have xp' : 0 < x := by linarith
  have nb := Real.logb_nonneg (by norm_num : (1:ℝ)<2) xp
  rw [← Real.mul_rpow tp.le (div_nonneg nb xp'.le)]
  apply Real.rpow_le_rpow (div_nonneg (logb_nonneg (by norm_num) xl) (by positivity)) _ hp
  refine le_trans (div_le_div_of_nonneg_right (logb_le_logb_of_le (by norm_num)
    (by positivity) (div_le_self xp'.le up)) (by positivity : 0 ≤ x/t)) ?_
  exact le_of_eq (by field_simp)

theorem time_uniform (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ) (ht : 0 < t) (Z : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
      Timed t Z (2*(1-ρ)) (2*ρ) (κ ρ+Δ) x (2 + M*err Δ x) := by
  obtain ⟨R,p,h⟩ := (BudgetTransfer.three_step_circuit hd (by linarith) le_rfl).uniformLog hd lo hi
  let m := (t:ℝ)^(2/7:ℝ)
  refine ⟨R*(1+m^2),by positivity,?_⟩
  filter_upwards [(smaller_scale ht).eventually h,(smaller_scale ht).eventually
    (eventually_ge_atTop 2),eventually_ge_atTop 2] with x now big large
  intro Δ pos le
  refine Timed.weaken (time_scaled (p:=2*(1-ρ)) (q:=2*ρ) (r:=κ ρ+Δ) (w:=2+R*err Δ (x/t))
    ht Z (now Δ pos le)) (by linarith) ?_
  have bound : xi (x/t) ≤ m*xi x := scaled_log ht big (by norm_num)
  have sq := pow_le_pow_left₀ (xi_floor big).1 bound 2
  rw [mul_pow] at sq
  unfold err
  linarith only [mul_le_mul_of_nonneg_left sq p.le,mul_nonneg p.le (sq_nonneg (xi x)),
    mul_nonneg p.le (mul_nonneg (sq_nonneg m) (sq_nonneg Δ))]

theorem time_sharp {ds : ℕ → ℝ} (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (ht : 0 < t) (Z : ℕ) (he : 0 < ε) (pos : ∀ᶠ N in atTop, 0 < ds N)
    (hs : Tendsto ds atTop (𝓝 0))
    (hξ : Tendsto (fun N : ℕ => xi (lg N)/ds N) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, Timed t Z (2*(1-ρ)) (2*ρ) (κ ρ+ds N) (lg N)
      (2 + (1/(2*(κ ρ)^2)+ε)*(ds N)^2) := by
  have grow : Tendsto (fun N => lg N/t) atTop atTop := (smaller_scale ht).comp logSize
  have enough := grow.eventually (eventually_ge_atTop 2)
  have small : Tendsto (fun N : ℕ => xi (lg N/t)/ds N) atTop (𝓝 0) := by
    have up := hξ.const_mul ((t:ℝ)^(2/7:ℝ))
    rw [mul_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [enough,pos] with i large p
      exact div_nonneg (xi_floor large).1 p.le
    · filter_upwards [enough,pos] with i large p
      simp only [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (scaled_log ht large (by norm_num)) p.le
  have q := (BudgetTransfer.three_step_circuit hd (by linarith) le_rfl).sharpLog hd lo hi
    he grow pos hs small
  filter_upwards [q] with N now
  exact time_scaled ht Z now

end
end ThinMatmul.WordRAM
