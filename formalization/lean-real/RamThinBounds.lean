import RamThinRun

/-! The scaled integer dimensions lie in a compact set of aspect ratios. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


theorem lg_ceiling (hn : 1 < N) (ha : 0 < A) (ht : 0 < t) :
    0 < ⌈(N:ℝ)^A⌉₊ ∧ A * lg N / t ≤ lg ⌈(N:ℝ)^A⌉₊ / t ∧
    lg ⌈(N:ℝ)^A⌉₊ / t ≤ A * lg N / t + 1 := by
  have nn : 1 < (N:ℝ) := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have p : 0 < (N:ℝ)^A := by positivity
  have le := Nat.le_ceil ((N:ℝ)^A)
  have cp : 0 < (⌈(N:ℝ)^A⌉₊:ℝ) := p.trans_le le
  have l := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) p le
  have u : (⌈(N:ℝ)^A⌉₊:ℝ) ≤ 2*(N:ℝ)^A := by
    linarith [Nat.ceil_lt_add_one p.le,Real.one_le_rpow nn.le ha.le]
  have r := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) cp u
  rw [Real.logb_rpow_eq_mul_logb_of_pos np] at l
  rw [logb_mul (by norm_num) p.ne',Real.logb_rpow_eq_mul_logb_of_pos np,
    show logb 2 2 = 1 by simp] at r
  refine ⟨by exact_mod_cast cp,div_le_div_of_nonneg_right l (by positivity),?_⟩
  rw [add_comm _ (1:ℝ),← sub_le_iff_le_add,← sub_div,div_le_iff₀ (by positivity)]
  unfold lg
  linarith [show (1:ℝ) ≤ t by exact_mod_cast ht]

theorem scaled_shape (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (ht : 0 < t) (hn : 1 < N)
    (big : 4*t/(A*B/(A+B)-γ) ≤ lg N) (ep : 0 < e) (le : (e:ℝ) ≤ (N:ℝ)^γ)
    (tiny : lg h ≤ ((A*B/(A+B)-γ)/4)*lg N) :
    let ρ := B/(A+B)
    let ε := 2*(A*B/(A+B)-γ)/(A+B)
    ThinShape (min ρ (1-ρ)) ρ ε ((A+B)/2 * lg N / t)
      ⌈(N:ℝ)^A⌉₊ e ⌈(N:ℝ)^B⌉₊ h t := by
  intro ρ ε
  have nn : 1 < (N:ℝ) := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have hp : 0 < lg N := Real.logb_pos (by norm_num) nn
  have tp : 0 < (t:ℝ) := by positivity
  have hh : 0 < A+B := by positivity
  have pp : 0 < ρ := by unfold ρ; positivity
  have qq : ρ < 1 := (div_lt_one hh).mpr (by linarith)
  have e₁ : 0 < ε := div_pos (mul_pos (by norm_num) (sub_pos.mpr gap)) hh
  have eq : κ ρ - ε = 2*γ/(A+B) := by unfold κ ρ ε; field_simp; ring
  have r := (lg_ceiling hn ha ht).2
  have c := (lg_ceiling hn hb ht).2
  have z := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (e:ℝ)) le
  rw [logb_rpow_eq_mul_logb_of_pos np] at z
  let y := (A+B)/2 * lg N / t
  have row : 2*(1-ρ)*y = A * lg N / t := by unfold ρ y; field_simp; ring
  have col : 2*ρ*y = B * lg N / t := by unfold ρ y; field_simp
  have loss : ε * y = (A*B/(A+B)-γ)*lg N / t := by unfold ε y; field_simp
  refine ⟨lt_min pp (by linarith),min_le_left ..,by linarith [min_le_right ρ (1-ρ)],
    e₁,sub_nonneg.mp (by rw [eq]; positivity),by positivity,?_,ht,?_,?_,?_,?_,?_,?_⟩
  · rw [loss,le_div_iff₀ tp]
    linarith only [(div_le_iff₀ (sub_pos.mpr gap)).mp big]
  · rw [row]; exact r.1
  · rw [row]; exact r.2
  · rw [col]; exact c.1
  · rw [col]; exact c.2
  · rw [eq,show 2*γ/(A+B)*y = γ*lg N/t by unfold y; field_simp]
    exact div_le_div_of_nonneg_right z tp.le
  · rw [show ε/4*y = (A*B/(A+B)-γ)/4*lg N/t by rw [show ε/4*y=ε*y/4 by ring,loss];ring]
    exact div_le_div_of_nonneg_right tiny tp.le

end
end ThinMatmul.WordRAM
