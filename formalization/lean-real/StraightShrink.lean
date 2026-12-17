import StraightSelection

namespace ThinMatmul.Aspect
namespace Scale
open Real Filter ShortListScale
open Population (ell r mesh_size)
open BlockVariance (sigma)
noncomputable section
variable {n d : ℕ} {x K : ℝ}

theorem eventually_log (A : ℝ) : ∀ᶠ x : ℝ in atTop, A*(logb 2 x)^66 ≤ x := by
  let C := max 1 A
  have hc : 1 ≤ C := le_max_left _ _
  have cp : 0 < C := by linarith
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have r := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/66)).bound (div_pos lp cp)
  filter_upwards [r,eventually_ge_atTop (2:ℝ)] with x bound high
  have xp : 0 < x := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg xp.le _)] at bound
  have le : C*(logb 2 x) ≤ x^(1/66:ℝ) := by
    rw [Real.logb]
    have e := (le_abs_self _).trans bound
    field_simp at e ⊢
    linarith
  have a : A ≤ C^66 := le_trans (le_max_right _ _)
    (le_self_pow₀ hc (by decide : (66:ℕ) ≠ 0))
  apply (mul_le_mul_of_nonneg_right a (pow_nonneg (show 0 ≤ logb 2 x by linarith [log_ge high]) 66)).trans
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg cp.le (by linarith [log_ge high])) le 66).trans
  rw [← Real.rpow_mul_natCast xp.le]
  norm_num

def small (K x : ℝ) := ((16*K)^30*8192^3)*(logb 2 x)^66 ≤ x

theorem Choice.scale_sq (h : Choice x n) : scale n ^ 2 ≤ 64*n*(logb 2 x)^4 := by
  have hn := h.big
  have root : (r n:ℝ)^2 ≤ 4*n := by
    rw [sq]
    exact_mod_cast (mesh_size (by omega : 257 ≤ n)).2.2
  have l := log_bound (n:=n) (by omega) h.two (le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) h.nx)
  have b := mul_le_mul root (pow_le_pow_left₀ (Nat.cast_nonneg _) l 4)
    (by positivity) (by positivity)
  unfold scale sigma
  push_cast
  linarith only [b]

theorem Choice.shrink (h : Choice x n) (good : small K x) :
    x*(2*K*scale n)^6 ≤ (n:ℝ)^6 := by
  have xp : 0 < x := by linarith [h.two]
  have np : (0:ℝ) < n := by linarith [(mass h.big h.le).1]
  have ut := pow_le_pow_left₀ (by positivity : 0 ≤ scale n ^ 2) h.scale_sq 3
  have s : (2*K*scale n)^6 ≤ (16*K)^6*(n:ℝ)^3*(logb 2 x)^12 := by
    have u := mul_le_mul_of_nonneg_left ut (by positivity : 0 ≤ (2*K)^6)
    linarith only [u]
  have b : x*(16*K)^6*(logb 2 x)^12 ≤ (n:ℝ)^3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    apply le_of_mul_le_mul_left _ xp
    have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h.next_mass 3)
      (by positivity : 0 ≤ (16*K)^30 * (logb 2 x)^60)
    have q := mul_le_mul_of_nonneg_right good (by positivity : 0 ≤ (n:ℝ)^15)
    linarith only [g,q]
  apply (mul_le_mul_of_nonneg_left s xp.le).trans
  linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (n:ℝ)^3)]

theorem Choice.fits (h : Choice x n) (good : small K x) :
    K*scale n ≤ (n:ℝ) := by
  have hi : (2*K*scale n)^6 ≤ (n:ℝ)^6 := (le_mul_of_one_le_left
    (by positivity) (by linarith [h.two] : 1 ≤ x)).trans (h.shrink good)
  have e := le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (Nat.cast_nonneg n) hi
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem Choice.lowPower (h : Choice x n) (good : small K x) (hk : 0<K)
    (dle : (d:ℝ) ≤ x/n) : 2*K*scale n*d ≤ x^(5/6:ℝ) := by
  have xp : 0 < x := by linarith [h.two]
  have np : (0:ℝ) < n := by linarith [(mass h.big h.le).1]
  have high := scale_one h.big
  refine (mul_le_mul_of_nonneg_left dle (show 0 ≤ 2*K*scale n by
    have : 0 ≤ scale n := by linarith
    positivity)).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast xp.le,show (5/6:ℝ)*(↑(6:ℕ):ℝ) = (↑(5:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,mul_pow,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (h.shrink good) (by positivity : 0 ≤ x^5)]

end
end Scale
end ThinMatmul.Aspect
