import BoundaryScale

/-!
# Inverting the sharp estimate at square first inputs

Write x = log₂ N. The upper calculation uses the integer scales of
Appendix I. The lower calculation allows an arbitrary constant loss
in the pointwise log-rank estimate quoted in Appendix D.
-/
namespace ThinMatmul.SharpBoundary
open Real Filter Topology
open ShortListScale (Φ)
noncomputable section
variable {η K D A C x : ℝ} {xs ε : ℕ → ℝ}

def gap (r e : ℝ) := r*√(e/2)

theorem gap_sq (r : ℝ) {e : ℝ} (h : 0 < e) :
    (gap r e)^2 = r^2*(e/2) := by
  rw [gap,mul_pow,Real.sq_sqrt (by positivity)]

theorem gap_zero (r : ℝ) (h : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => gap r (ε i)) atTop (𝓝 0) := by
  simpa [gap] using ((h.div_const 2).sqrt).const_mul r

theorem xi_floor (hx : 2 ≤ x) : 0 ≤ xi x ∧ 1/x ≤ (xi x)^2 := by
  have xp : 0 < x := by linarith
  have g : 1 ≤ logb 2 x :=
    (le_logb_iff_rpow_le (by norm_num) xp).mpr (by simpa using hx)
  have lp : 0 < logb 2 x := by linarith
  unfold xi
  refine ⟨by positivity,?_⟩
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ logb 2 x/x)]
  push_cast
  calc
    1/x = (1/x)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (1/x)^((2/7:ℝ)*2) := Real.rpow_le_rpow_of_exponent_ge
      (by positivity) (by rw [div_le_iff₀ xp]; linarith) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right g xp.le)
        (by norm_num)

theorem gap_ratio {r : ℝ} (hr : 0 < r) (hx : Tendsto xs atTop atTop)
    (pos : ∀ᶠ i in atTop, 0 < ε i)
    (small : Tendsto (fun i => xi (xs i)^2 / ε i) atTop (𝓝 0)) :
    Tendsto (fun i => xi (xs i)/gap r (ε i)) atTop (𝓝 0) := by
  have h := (small.const_mul (2/r^2)).sqrt
  rw [mul_zero,Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [pos, hx.eventually (eventually_ge_atTop 2)] with i p h
  have g : 0 < gap r (ε i) := by unfold gap; positivity
  have t := (xi_floor h).1
  calc
    _ = √((xi (xs i)/gap r (ε i))^2) := by
      congr 1
      rw [div_pow, gap_sq r p]
      field_simp
    _ = _ := Real.sqrt_sq (by positivity)

theorem square_upper (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A) (hc : 0 ≤ C)
    (lo : 0 < η) (hi : η < 1) (hx : Tendsto xs atTop atTop)
    (pos : ∀ᶠ i in atTop, 0 < ε i) (he : Tendsto ε atTop (𝓝 0))
    (small : Tendsto (fun i => xi (xs i)^2/ε i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      let Δ := gap (1-η) (ε i)
      let n := selected (1/2) Δ (xs i)
      let q := quotient K D n (xs i)
      ∃ M : ℕ, 1 ≤ M ∧ (M:ℝ)^2 ≤ n ∧
        (1/2+Δ)*xs i+xs i/n ≤ 1/2*xs i+2*(1/2)*M*q-A*xs i/n ∧
        (2*(M:ℝ)^2*q/n + C*((Φ n:ℝ)+M*q/(n:ℝ)))/xs i ≤ ε i := by
  have r : 0 < 1-η := by linarith
  have gp : ∀ᶠ i in atTop, 0 < gap (1-η) (ε i) :=
    pos.mono fun i p => mul_pos r (Real.sqrt_pos.mpr (by positivity))
  have h := sharp_scales hK hD hA (by norm_num : (0:ℝ) < 1/2) hc lo hx gp
    (gap_zero _ he) (gap_ratio r hx pos small)
  filter_upwards [h,pos] with i w p
  obtain ⟨M,hm,hM,hw,work⟩ := w
  refine ⟨M,hm,hM,hw,work.trans ?_⟩
  rw [gap_sq _ p]
  have a : (1-η)^2 ≤ 1-η := by nlinarith
  have b : (1/(2*(1/2:ℝ)^2)+η)*(1-η)^2 ≤ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right b p.le]


/-- Numerical consequence of the external bilinear rank lower bound.
For every fixed bit loss R the bound beats the entire allowed excess
ε x at the larger width. -/
theorem square_lower {R : ℝ} (hr : 0 ≤ R) (lo : 0 < η)
    (hx : Tendsto xs atTop atTop) (pos : ∀ᶠ i in atTop, 0 < ε i)
    (he : Tendsto ε atTop (𝓝 0))
    (small : Tendsto (fun i => xi (xs i)^2/ε i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      let Δ := gap (1+η) (ε i)
      (2+ε i)*xs i < (2+Δ^2/(2*(1/2)*(1/2+Δ)))*xs i - R := by
  have low := small.const_mul R
  rw [mul_zero] at low
  have delta := gap_zero (1+η) he
  filter_upwards [low.eventually (gt_mem_nhds lo),
    delta.eventually (gt_mem_nhds (show 0 < η/2 by positivity)),
    hx.eventually (eventually_ge_atTop 2),pos] with i e d l p
  have x : 0 < xs i := by linarith
  have g : 0 < gap (1+η) (ε i) := by unfold gap; positivity
  have a := (xi_floor l).2
  have v : R < η*ε i*xs i := by
    have cost := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a p.le) hr
    have le := lt_of_le_of_lt cost e
    field_simp at le
    linarith
  have w : (1+η)*ε i < gap (1+η) (ε i)^2/(2*(1/2)*(1/2+gap (1+η) (ε i))) := by
    rw [gap_sq _ p, lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right d (show 0 < (1+η)*ε i by positivity)]
  dsimp only
  linarith only [v,mul_lt_mul_of_pos_right w x]


open GroupedRect (BlockProgram)
open GroupedWidth (Program)
universe u

/-- The widened I.1 circuit at square inputs. Only the one-step
guarantees are inputs. The width parameter does not enter this
hypothesis, so the same construction works for all choices of η. -/
def Wider (K D A C : ℝ) (start : ℕ) : Prop :=
  ∀ (N n M : ℕ), start ≤ n → 1 ≤ M → M^2 ≤ n →
    let x := logb 2 (N:ℝ)
    let q := quotient K D n x
    3*(n:ℝ)^2*Φ n ≤ x →
      ∀ (F : Type u) [Field F], ∃ (k : ℕ) (B : BlockProgram F N N k),
        B.Correct ∧ (2:ℝ)^(1/2*x+2*(1/2)*(M:ℝ)*q-A*x/n) ≤ k ∧
        (B.work:ℝ) ≤ (2:ℝ)^(2*x+ (2*(M:ℝ)^2*q/n + C*((Φ n:ℝ)+M*q/(n:ℝ))))

/-- The attainable side of the square-input corollary, with ordinary
matrix semantics and the ceiling on the number of columns. -/
theorem square_program {start : ℕ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A) (hc : 0 ≤ C)
    (build : Wider.{u} K D A C start)
    (lo : 0 < η) (hi : η < 1) (pos : ∀ᶠ N in atTop, 0 < ε N)
    (he : Tendsto ε atTop (𝓝 0))
    (small : Tendsto (fun N : ℕ => xi (logb 2 (N:ℝ))^2/ε N) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, ∀ (F : Type u) [Field F],
      ∃ P : Program F N ⌈(N:ℝ)^(1/2+gap (1-η) (ε N))⌉₊,
        P.Correct ∧ (P.work:ℝ) ≤ (N:ℝ)^(2+ε N) := by
  let xs (N : ℕ) := logb 2 (N:ℝ)
  have hx : Tendsto xs atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have sc := square_upper hK hD hA hc lo hi hx pos he small
  have av := selected_available (by norm_num : (0:ℝ) < 1/2) hx
    (gap_zero (1-η) he) (le_max_left 2 start)
  filter_upwards [sc,av,hx.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with N price available x0 np
  let Δ := gap (1-η) (ε N)
  let n := selected (1/2) Δ (xs N)
  obtain ⟨M,m,limit,width,work⟩ := price
  have level : start ≤ n := (le_max_right _ _).trans available.1
  have hp : 0 < (N:ℝ) := by exact_mod_cast np
  have pow (a : ℝ) : (N:ℝ)^a = (2:ℝ)^(a*xs N) := by
    rw [mul_comm a,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb
      (by norm_num : (0:ℝ) < 2) (by norm_num) hp]
  intro F hF
  obtain ⟨k,B,ok,wide,cost⟩ := build N n M level m (by exact_mod_cast limit) available.2.2.1 F
  have fit : ⌈(N:ℝ)^(1/2+Δ)⌉₊ ≤ k := by
    apply Nat.ceil_le.mpr
    rw [pow]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((le_add_of_nonneg_right (div_nonneg x0.le (Nat.cast_nonneg n))).trans width)) wide
  refine ⟨.crop fit B,Program.crop_correct fit B ok,?_⟩
  rw [pow (2+ε N)]
  apply cost.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := (div_le_iff₀ x0).mp work
  rw [add_mul]
  exact add_le_add_right h _

end
end ThinMatmul.SharpBoundary
