import GrowSchedule
import StripBaseBounds
import SeedAlmost

/-! A seed at logarithmic size d still has room for slack 1/x
when d is at least the cube of the outer logarithm. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace ThinMatmul.Border.Grow
open Real Filter
universe u

theorem eventually_ell (a : ℝ) : ∀ᶠ x:ℝ in atTop, a ≤ (Rate.ell x:ℝ) := by
  obtain ⟨t,ht⟩ := eventually_atTop.1
    ((Real.tendsto_logb_atTop (show (1:ℝ)<2 by norm_num)).eventually (eventually_ge_atTop a))
  filter_upwards [eventually_ge_atTop t] with x hx
  exact (ht (2+x) (by linarith)).trans (Nat.le_ceil _)

theorem seed_slack {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (A : ℝ) :
    ∀ᶠ x:ℝ in atTop, ∀ y : ℝ, (Rate.ell x:ℝ)^3 ≤ y →
      0 < y ∧ 1 ≤ c*y ∧ (2:ℝ)^(A-r*y) ≤ 1/x := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ell 1,
    eventually_ell (1/c),eventually_ell ((|A|+1)/r)] with x xp h1 h2 h3
  intro y hy
  let l := (Rate.ell x:ℝ)
  have e : logb 2 x ≤ l :=
    (Real.logb_le_logb_of_le (show (1:ℝ)<2 by norm_num) xp (show x≤2+x by linarith)).trans
      (Nat.le_ceil _)
  have yl : l ≤ y := (by simpa using pow_le_pow_right₀ h1 (show 1≤3 by decide) : l ≤ l^3).trans hy
  have a : |A|+1 ≤ l*r := (div_le_iff₀ hr).mp h3
  have p : l*l ≤ y := (pow_two l).symm.le.trans
    ((pow_le_pow_right₀ h1 (show 2 ≤ 3 by decide)).trans hy)
  have bound : A-r*y ≤ -logb 2 x := by
    have t := mul_le_mul_of_nonneg_right a (show 0 ≤ l from zero_le_one.trans h1)
    have z := le_mul_of_one_le_right (abs_nonneg A) h1
    linarith only [t,z,le_abs_self A,e,mul_le_mul_of_nonneg_left p hr.le]
  refine ⟨zero_lt_one.trans_le (h1.trans yl),?_,?_⟩
  · rw [mul_comm];exact (div_le_iff₀ hc).mp (h2.trans yl)
  · refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) bound).trans_eq ?_
    rw [rpow_neg (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) xp,one_div]

theorem seed_panels {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) :
    ∀ᶠ x:ℝ in atTop, ∀ d : ℕ, (Rate.ell x:ℝ)^3 ≤ d →
    ∀ (K : Type u) [Field K], Strip.Small K δ d (2*(d:ℝ)) (1/x) (Flex.c δ) := by
  let a₀ := δ/6
  let ε := a₀^2
  have ap : 0 < a₀ := by unfold a₀;positivity
  have al : a₀ ≤ 1/2 := by unfold a₀;linarith
  have ep : 0 < ε := by unfold ε;positivity
  have cp : 0 < Flex.c δ := by unfold Flex.c;positivity
  obtain ⟨R,H,_,hh,make⟩ := (BudgetTransfer.three_step_circuit ap al le_rfl).below_log ap
  have hp := zero_lt_one.trans_le hh
  have rate : 0 < ε^3/H*δ := by positivity
  filter_upwards [seed_slack rate cp (R*Cascade.penalty ε)] with x start
  intro d h K inst a b la ua lb ub
  obtain ⟨yp,large,save⟩ := start d h
  obtain ⟨ρ,u,lo,hi,xl,ea,eb,vol,gain,har⟩ := Strip.formula_coordinates hd yp la ua lb ub
  have up := (mul_pos hd yp).trans_le xl
  have bound : 2*ε ≤ Cascade.κ ρ := gain
  have fit : ε ≤ Cascade.κ ρ := by linarith only [bound,ep]
  obtain ⟨Q,valid,paid⟩ := make ρ ε u lo hi ep fit up.le
  have rank := (exact_terms (Cascade.decompose K valid)).ranked
  have room : 2*Flex.c δ*d ≤ (Cascade.κ ρ-ε)*u := by
    have e : 2*Flex.c δ ≤ ε*δ := by
      unfold Flex.c ε a₀
      linarith only [show 0 ≤ δ^3 by positivity]
    linarith only [mul_le_mul_of_nonneg_right bound up.le,mul_le_mul_of_nonneg_left xl ep.le,
      mul_le_mul_of_nonneg_right e yp.le]
  obtain ⟨pos,wide⟩ := Strip.width_floor large room
  refine ⟨Cascade.columns ρ u ε,Q.products,pos,?_,?_,wide,?_⟩
  · rw [← ea,← eb]
    exact rank
  · refine paid.products.trans ?_
    rw [Cascade.vol,vol,mul_comm (1+1/x)]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
    rw [← rpow_add (by norm_num : (0:ℝ)<2)]
    refine le_trans ?_ save
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left xl (by positivity : 0 ≤ ε^3/H)]
  · exact le_trans (by linarith only [har,large]) wide

end ThinMatmul.Border.Grow
end
