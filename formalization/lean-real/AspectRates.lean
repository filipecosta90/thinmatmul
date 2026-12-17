import Aspect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The fixed-shape consequence and the long-side example of Appendix G.
Here L denotes the binary logarithm of the base dimension. -/
namespace ThinMatmul.Aspect
open Shape Filter Topology
noncomputable section

variable {C L : ℝ}

def Size.scale (s : Size) (L : ℝ) (h : 0 < L) : Size where
  a := s.a*L
  b := s.b*L
  c := s.c*L
  hc := mul_nonneg s.hc h.le
  cb := mul_le_mul_of_nonneg_right s.cb h.le
  ba := mul_le_mul_of_nonneg_right s.ba h.le

theorem homogeneous (s : Size) (h : 0 < L) : (s.scale L h).x = s.x*L := by
  change exponent (s.a*L) (s.b*L) (s.c*L) = exponent s.a s.b s.c * L
  rcases s.hc.eq_or_lt with eq|hc
  · rw [← eq, zero_mul, zero, zero, add_mul]
  have hb := hc.trans_le s.cb
  have ha := hb.trans_le s.ba
  have scaled : threshold (s.a*L) (s.b*L) = threshold s.a s.b * L := by
    unfold threshold
    rw [← add_mul]
    field_simp
  rw [exponent, exponent, ite_eq_right (mul_pos hc h).ne', ite_eq_right hc.ne',
      omega_sorted (mul_pos hc h) (mul_le_mul_of_nonneg_right s.ba h.le)
        (mul_le_mul_of_nonneg_right s.cb h.le), omega_sorted hc s.ba s.cb,
      scaled]
  simp only [mul_lt_mul_iff_left₀ h]
  split
  · ring
  · unfold curve reciprocalSum
    field_simp

theorem log_ge (h : 2 ≤ L) : 1 ≤ Real.logb 2 L := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact h

theorem err_scaled (s : Size) (h : 0 < L) (hc : 1 ≤ C) (size : s.a+s.b ≤ C)
    (large : C+2 ≤ L) :
    1+(s.scale L h).err ≤ (1+2*C)*((Real.logb 2 L)/L)^(2/5:ℝ)*L := by
  have big : 2 ≤ L := by linarith
  have hp : 0 < C := by linarith
  have hl := log_ge big
  have ht : 0 < Real.logb 2 L := by linarith
  let r := L^(3/5:ℝ) * (Real.logb 2 L)^(2/5:ℝ)
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (by norm_num)) (Real.one_le_rpow hl (by norm_num))
  have scale : ((Real.logb 2 L)/L)^(2/5:ℝ)*L = r := by
    rw [Real.div_rpow ht.le h.le, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    unfold r
    rw [mul_right_comm _ ((Real.logb 2 L)^(2/5:ℝ)), ← Real.rpow_add h]
    norm_num [mul_comm]
  rw [mul_assoc, scale]
  have maxarg : s.a*L+s.b*L ≤ C*L := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right size h.le
  have e : (s.scale L h).err ≤ psi (C*L) :=
    (min_le_left _ _).trans (psi_mono
      (add_nonneg (mul_nonneg (s.hb.trans s.ba) h.le) (mul_nonneg s.hb h.le)) maxarg)
  have logs : Real.logb 2 (2+C*L) ≤ 2*Real.logb 2 L := by
    have w := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by positivity : 0 < 2+C*L) (show 2+C*L ≤ L^2 by nlinarith)
    rw [Real.logb_pow] at w
    norm_num at w
    exact w
  have u : psi (C*L) ≤ 2*C*r := by
    unfold psi r
    rw [Real.mul_rpow hp.le h.le]
    have a : C^(3/5:ℝ) ≤ C :=
      (Real.rpow_le_rpow_of_exponent_le hc (by norm_num : (3/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have b : (Real.logb 2 (2+C*L))^(2/5:ℝ) ≤ 2*(Real.logb 2 L)^(2/5:ℝ) := by
      apply (Real.rpow_le_rpow (log_pos (by positivity)).le logs (by norm_num : (0:ℝ) ≤ 2/5)).trans
      rw [Real.mul_rpow (by norm_num) ht.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by norm_num : (2/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)
    apply (mul_le_mul (mul_le_mul_of_nonneg_right a (show 0 ≤ L^(3/5:ℝ) by positivity)) b
      (Real.rpow_nonneg (log_pos (by positivity)).le _) (by positivity)).trans
    exact le_of_eq (by ring)
  linarith

/-- For a+b ≤ C the constant in the exponent depends only on C and the
two absolute local constants. This gives uniformity on compact sets. -/
theorem fixed {P : Size → ℝ → Prop} {B K : ℝ} (R : Rules P B K)
    (s : Size) (h : 0 < L) (hc : 1 ≤ C) (size : s.a+s.b ≤ C) (large : C+2 ≤ L) :
    P (s.scale L h)
      ((s.x + (3*(K+1)*(B+4)*(1+2*C))*((Real.logb 2 L)/L)^(2/5:ℝ))*L) := by
  apply R.mono (growing R _)
  rw [homogeneous]
  have hk := R.cost
  have hb := R.cutoff
  have mul := mul_le_mul_of_nonneg_left (err_scaled s h hc size large)
    (show 0 ≤ 3*(K+1)*(B+4) by
      have : 0 ≤ K := by linarith
      have : 0 ≤ B := by linarith
      positivity)
  linarith


/-- The companion's long-side example follows from the shorter side bound. -/
theorem long_bound (h : 2 ≤ L) :
    (1+chi L) * (L/Real.logb 2 L)^(1/4:ℝ) ≤ 4*L := by
  have hp : 0 < L := by linarith
  have hl := log_ge h
  have lt : 0 < Real.logb 2 L := by linarith
  have hs := (log_compare h).2
  have hc : chi L ≤ 2*(L^(3/4:ℝ)*(Real.logb 2 L)^(1/4:ℝ)) := by
    unfold chi
    have up := Real.rpow_le_rpow (log_pos hp.le).le hs (by norm_num : (0:ℝ) ≤ 1/4)
    rw [Real.mul_rpow (by norm_num) lt.le] at up
    have two : (2:ℝ)^(1/4:ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have up' := up.trans (mul_le_mul_of_nonneg_right two (by positivity))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left up' (by positivity)
  have base : 1 ≤ chi L := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (by norm_num))
    (Real.one_le_rpow (log_one hp.le) (by norm_num))
  apply (mul_le_mul_of_nonneg_right (show 1+chi L ≤
    4*(L^(3/4:ℝ)*(Real.logb 2 L)^(1/4:ℝ)) by linarith)
      (show 0 ≤ (L/Real.logb 2 L)^(1/4:ℝ) by positivity)).trans
  rw [Real.div_rpow hp.le lt.le]
  have r : L^(3/4:ℝ)*L^(1/4:ℝ) = L := by rw [← Real.rpow_add hp]; norm_num
  have nz : (Real.logb 2 L)^(1/4:ℝ) ≠ 0 := by positivity
  field_simp
  exact r.le

theorem long_error {k l : ℕ → ℝ} (large : Tendsto l atTop atTop)
    (positive : ∀ᶠ i in atTop, 1 ≤ k i)
    (small : Tendsto (fun i => k i/(l i/Real.logb 2 (l i))^(1/4:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (1+min (psi ((k i+1)*l i)) (chi (l i)))*k i/l i)
      atTop (𝓝 0) := by
  have rhs := small.const_mul 4
  rw [mul_zero] at rhs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) rhs ?_ ?_
  · filter_upwards [positive,large.eventually (eventually_ge_atTop 2)] with i hk hl
    have h : 0 < k i := by linarith
    have hp : 0 < l i := by linarith
    have p := psi_nonneg (show 0 ≤ (k i+1)*l i by positivity)
    have c := chi_nonneg hp.le
    positivity
  · filter_upwards [positive,large.eventually (eventually_ge_atTop 2)] with i hk hl
    have h : 0 < k i := by linarith
    have hp : 0 < l i := by linarith
    have ht : 0 < Real.logb 2 (l i) := zero_lt_one.trans_le (log_ge hl)
    have up := mul_le_mul_of_nonneg_right (add_le_add_right
      (min_le_right (psi ((k i+1)*l i)) (chi (l i))) 1)
      (show 0 ≤ (l i/Real.logb 2 (l i))^(1/4:ℝ) by positivity)
    rw [← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (up.trans (long_bound hl)) h.le]

end
end ThinMatmul.Aspect
