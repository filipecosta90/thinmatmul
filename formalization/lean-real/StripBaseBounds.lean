import StripNumerics

/-! A fixed distance below the normalized threshold suffices for the initial
rectangular formulas. Both savings and minimum width are uniform over shapes. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ThinMatmul.Border.Strip
open Filter Real
variable {a b y δ : ℝ}

theorem formula_coordinates (hd : 0 < δ) (hy : 0 < y)
    (al : δ*y ≤ a) (au : a ≤ 3*y) (bl : δ*y ≤ b) (bu : b ≤ 3*y) :
    ∃ ρ x : ℝ, δ/6 ≤ ρ ∧ ρ ≤ 1-δ/6 ∧ δ*y ≤ x ∧
    2*(1-ρ)*x = a ∧ 2*ρ*x = b ∧ 2*x = a+b ∧
    2*(δ/6)^2 ≤ Cascade.κ ρ ∧ a*b/(a+b) ≤ 2*y := by
  have ap := (mul_pos hd hy).trans_le al
  have bp := (mul_pos hd hy).trans_le bl
  have p := add_pos ap bp
  let ρ := b/(a+b)
  have den : δ/6*(a+b) ≤ δ*y := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add au bu) hd.le]
  have l : δ/6 ≤ ρ := (le_div_iff₀ p).mpr (den.trans bl)
  have u : ρ ≤ 1-δ/6 := (div_le_iff₀ p).mpr (by linarith only [den,al])
  refine ⟨ρ,(a+b)/2,l,u,by linarith only [al,bl],?_,?_,by ring,?_,?_⟩
  · unfold ρ
    field_simp
    ring
  · unfold ρ
    field_simp
  · unfold Cascade.κ
    linarith only [mul_le_mul l (show δ/6 ≤ 1-ρ by linarith only [u])
      (by positivity) ((by positivity : 0 ≤ δ/6).trans l)]
  · apply (div_le_iff₀ p).mpr
    nlinarith [sq_nonneg (a-b),mul_le_mul_of_nonneg_right (add_le_add au bu) p.le,
      mul_pos hy p]

theorem width_floor {t c : ℝ} (h : 1 ≤ c*y) (room : 2*c*y ≤ t) :
    0 < ⌊(2:ℝ)^t⌋₊ ∧ c*y ≤ logb 2 ⌊(2:ℝ)^t⌋₊ := by
  have pos : 0 < (2:ℝ)^t := by positivity
  have size : c*y+1 ≤ logb 2 ((2:ℝ)^t) := by
    apply (le_logb_iff_rpow_le (by norm_num) pos).mpr
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h,room])
  have slack : (2:ℝ)^(-(c*y)) ≤ 1 := by
    exact rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [h])
  obtain ⟨hp,_,_,low,_⟩ := down slack pos size (zero_le_one.trans h)
  exact ⟨hp,le_trans (by linarith only [size]) low⟩

end ThinMatmul.Border.Strip
