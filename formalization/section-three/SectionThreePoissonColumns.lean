import SectionThreePoissonFinal
import BorderWidthsCycle
import MeshColumns

/-! The two equal dimensions make the median logarithm exactly log₂ N,
even for more than N output columns. The residual term in the rank bound
therefore has a constant independent of the column exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ThinMatmul.Border.Refresh.Poisson
open Real Aspect
universe u

private theorem column_curve {x y β : ℝ} (hx : 0<x) (hy : 0≤y)
    (lo : 1/2 ≤ β) (hi : y ≤ β*x) :
    exponent x x y ≤ x*(1+β+1/(4*β)) := by
  have bp : 0 < β := by linarith
  have h : Shape.threshold x x ≤ β*x := by
    rw [show Shape.threshold x x = 1/2*x by unfold Shape.threshold;field_simp;ring]
    exact mul_le_mul_of_nonneg_right lo hx.le
  have pos : 0 < β*x := by positivity
  have eq : Shape.curve x x (β*x) = x*(1+β+1/(4*β)) := by
    rw [← Shape.curve_cycle (β*x),square_tail pos hx]
    field_simp
    ring
  rw [←eq]
  rcases le_total y x with small|large
  · obtain ⟨_,_,p,_⟩ := pad hx le_rfl hy small
    rw [p]
    exact curve_mono hx hx (le_max_right ..) (max_le hi h)
  have yp := hx.trans_le large
  rw [exponent,ite_eq_right yp.ne']
  exact (Shape.omega_upper hx hx yp).trans
    (curve_mono hx hx ((Shape.threshold_bounds hx hx).2.1.le.trans large) hi)

theorem columns_le (K : Type u) [Field K] (N : ℕ) (big : 2 ≤ N)
    {β : ℝ} (lo : 1/2 ≤ β) {m : ℕ} (pos : 0 < m) (fit : (m:ℝ) ≤ (N:ℝ)^β) :
    ∃ r : ℕ, Ranked r (multiplication K N N m) ∧
      (r:ℝ) ≤ (N:ℝ)^(1+β+1/(4*β)) * 2^(Global.absolute*(logb 2 (2+logb 2 N))^2) := by
  have n : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have np : 0 < (N:ℝ) := zero_lt_one.trans n
  have mp : 0 < (m:ℝ) := by exact_mod_cast pos
  let x := logb 2 N
  let y := logb 2 m
  have hx : 0 < x := logb_pos (by norm_num) n
  have hy : 0 ≤ y := logb_nonneg (by norm_num) (by exact_mod_cast pos)
  have hi := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) mp fit
  rw [logb_rpow_eq_mul_logb_of_pos np] at hi
  have out : ∃ r : ℕ, Ranked r (multiplication K N N m) ∧
      (r:ℝ) ≤ 2^(exponent x x y + Global.absolute*(logb 2 (2+x))^2) := by
    rcases le_total m N with a|a
    · exact all_shapes K pos a le_rfl
    obtain ⟨r,cost,le⟩ := all_shapes K (show 0 < N by omega) le_rfl a
    have eq : exponent y x x = exponent x x y := by
      have yp := hx.trans_le (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) np
        (Nat.cast_le.mpr a))
      rw [exponent,exponent,ite_eq_right hx.ne',ite_eq_right yp.ne',
        Shape.omega_cycle yp hx hx]
    rw [←eq]
    exact ⟨r,cyclic cost,le⟩
  obtain ⟨r,cost,bound⟩ := out
  refine ⟨r,cost,bound.trans ?_⟩
  rw [rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (column_curve hx hy lo hi)).trans_eq ?_
  rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2),show (2:ℝ)^x = N from
    Real.rpow_logb (by norm_num) (by norm_num) np]

theorem columns_bound (K : Type u) [Field K] (N : ℕ) (big : 2 ≤ N)
    {β : ℝ} (lo : 1/2 ≤ β) :
    ∃ r : ℕ, Ranked r (multiplication K N N ⌊(N:ℝ)^β⌋₊) ∧
      (r:ℝ) ≤ (N:ℝ)^(1+β+1/(4*β)) * 2^(Global.absolute*(logb 2 (2+logb 2 N))^2) := by
  have h : 1 ≤ (N:ℝ)^β :=
    one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
  exact columns_le K N big lo (Nat.floor_pos.mpr h) (Nat.floor_le (by linarith))

/-- One estimate absorbs the shifted logarithm for either rounding. -/
private theorem residual (N : ℕ) (hn : 4 ≤ N) :
    2 ≤ logb 2 N ∧
    Global.absolute*(logb 2 (2+logb 2 N))^2 ≤
      (4*Global.absolute)*(logb 2 (logb 2 N))^2 := by
  let x := logb 2 N
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have low : 2 ≤ x := by
    rw [show x = logb 2 N from rfl,le_logb_iff_rpow_le (by norm_num) np,rpow_two]
    norm_num
    exact_mod_cast hn
  have pos : 0 ≤ logb 2 (2+x) := logb_nonneg (by norm_num) (by linarith)
  have up : logb 2 (2+x) ≤ 2 * logb 2 x := by
    have eq : logb 2 (x^2) = 2 * logb 2 x := by rw [logb_pow];norm_num
    rw [←eq]
    exact logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
  refine ⟨low,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos up 2) Global.absolute_pos.le).trans_eq
    (by unfold x;ring)

theorem columns_large (K : Type u) [Field K] (N : ℕ) (hn : 4 ≤ N)
    {β : ℝ} (lo : 1/2 ≤ β) :
    ∃ r : ℕ, Ranked r (multiplication K N N ⌊(N:ℝ)^β⌋₊) ∧
      (r:ℝ) ≤ (N:ℝ)^(1+β+1/(4*β)) * 2^((4*Global.absolute)*(logb 2 (logb 2 N))^2) := by
  obtain ⟨r,rank,price⟩ := columns_bound K N (by omega) lo
  refine ⟨r,rank,price.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  exact (residual N hn).2

/-- A ceiling costs at most one extra bit in the exponent. -/
theorem columns_ceil (K : Type u) [Field K] (N : ℕ) (hn : 4 ≤ N)
    {β : ℝ} (lo : 1/2 ≤ β) :
    ∃ r : ℕ, Ranked r (multiplication K N N ⌈(N:ℝ)^β⌉₊) ∧
      (r:ℝ) ≤ (N:ℝ)^(1+β+1/(4*β)) *
        2^((4*Global.absolute+1)*(logb 2 (logb 2 N))^2) := by
  let x := logb 2 N
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have nl : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨low,priceLog⟩ := residual N hn
  change 2 ≤ x at low
  have xp : 0 < x := by linarith
  have bp : 0 < β := by linarith
  have extra : (N:ℝ)^(1/x) = 2 := by
    have h : (2:ℝ)^x = N := rpow_logb (by norm_num) (by norm_num) np
    rw [←h,←rpow_mul (by norm_num : (0:ℝ)≤2),mul_one_div,div_self xp.ne',rpow_one]
  have one := one_le_rpow nl bp.le
  have fit : (⌈(N:ℝ)^β⌉₊:ℝ) ≤ (N:ℝ)^(β+1/x) := by
    rw [rpow_add np,extra]
    linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^β)]
  have lift : β ≤ β+1/x := le_add_of_nonneg_right (by positivity)
  obtain ⟨r,rank,price⟩ := columns_le K N (by omega) (lo.trans lift)
    (Nat.ceil_pos.mpr (by positivity)) fit
  have width : 1+(β+1/x)+1/(4*(β+1/x)) ≤ (1+β+1/(4*β))+1/x := by
    linarith only [one_div_le_one_div_of_le (by positivity : 0 < 4*β)
      (mul_le_mul_of_nonneg_left lift (by norm_num : (0:ℝ) ≤ 4))]
  have lb : 1 ≤ logb 2 x :=
    (le_logb_iff_rpow_le (by norm_num) xp).mpr (by rwa [rpow_one])
  refine ⟨r,rank,price.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le nl width)
    (by positivity)).trans ?_
  rw [rpow_add np,extra,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have merge (u : ℝ) : 2*(2:ℝ)^u = (2:ℝ)^(1+u) := by
    rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one]
  rw [merge]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  change 1+Global.absolute*(logb 2 (2+x))^2 ≤ (4*Global.absolute+1)*(logb 2 x)^2
  unfold x at *
  linarith only [priceLog,one_le_pow₀ (n:=2) lb]

end ThinMatmul.Border.Refresh.Poisson
end
