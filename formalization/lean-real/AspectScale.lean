import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Choosing the longest tile in Appendix G

The balanced cutoff T satisfies T χ(b) = b². With the logarithm
frozen at b, the two powers of T that control width and overhead
simplify to b and χ(b) respectively. The change in that logarithm
costs at most a factor three throughout the tile range.
-/
namespace ThinMatmul.Aspect
noncomputable section
variable {a b x y : ℝ}

def psi (s : ℝ) := s^(3/5:ℝ) * (Real.logb 2 (2+s))^(2/5:ℝ)
def chi (s : ℝ) := s^(3/4:ℝ) * (Real.logb 2 (2+s))^(1/4:ℝ)
def balanced (b : ℝ) := b^(5/4:ℝ) / (Real.logb 2 (2+b))^(1/4:ℝ)
def tile (a b : ℝ) := min a (balanced b)

theorem log_one (hx : 0 ≤ x) : 1 ≤ Real.logb 2 (2+x) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith),Real.rpow_one]
  exact le_add_of_nonneg_right hx

theorem log_pos (hx : 0 ≤ x) : 0 < Real.logb 2 (2+x) :=
  zero_lt_one.trans_le (log_one hx)

theorem log_mono (hx : 0 ≤ x) (h : x ≤ y) :
    Real.logb 2 (2+x) ≤ Real.logb 2 (2+y) :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

theorem log_small (hx : 0 ≤ x) (small : x ≤ 2) : Real.logb 2 (2+x) ≤ 2 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith),Real.rpow_two]
  linarith

theorem log_le (hx : 2 ≤ x) : Real.logb 2 (2+x) ≤ x := by
  have ln2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at ln2
  have h := Real.log_le_sub_one_of_pos (show 0 < (2+x)/(2:ℝ)^2 by linarith)
  rw [Real.log_div (by linarith) (by norm_num),Real.log_pow] at h
  norm_num at h
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

theorem psi_nonneg (hx : 0 ≤ x) : 0 ≤ psi x :=
  mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg (log_pos hx).le _)

theorem chi_nonneg (hx : 0 ≤ x) : 0 ≤ chi x :=
  mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg (log_pos hx).le _)

theorem psi_mono (hx : 0 ≤ x) (h : x ≤ y) : psi x ≤ psi y :=
  mul_le_mul (Real.rpow_le_rpow hx h (by norm_num))
    (Real.rpow_le_rpow (log_pos hx).le (log_mono hx h) (by norm_num))
    (Real.rpow_nonneg (log_pos hx).le _) (Real.rpow_nonneg (hx.trans h) _)

theorem psi_ge (hx : 1 ≤ x) : x^(3/5:ℝ) ≤ psi x :=
  le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (log_one (by linarith)) (by norm_num))

theorem chi_small (hb : 0 ≤ b) (small : b ≤ 2) : chi b ≤ 2 := by
  calc
    _ ≤ (2:ℝ)^(3/4:ℝ) * 2^(1/4:ℝ) := mul_le_mul
      (Real.rpow_le_rpow hb small (by norm_num))
      (Real.rpow_le_rpow (log_pos hb).le (log_small hb small) (by norm_num))
      (Real.rpow_nonneg (log_pos hb).le _) (by positivity)
    _ = 2 := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; norm_num

theorem balanced_ge (hb : 2 ≤ b) : b ≤ balanced b := by
  have hp : 0 < b := by linarith
  have hl := log_pos hp.le
  rw [balanced,le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hl.le (log_le hb) (by norm_num : (0:ℝ) ≤ 1/4)) hp.le).trans ?_
  rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add hp,Real.rpow_one]

theorem tile_bounds (hb : 2 ≤ b) (ha : b ≤ a) : b ≤ tile a b ∧ tile a b ≤ a :=
  ⟨le_min ha (balanced_ge hb),min_le_left _ _⟩

theorem balanced_mul (hb : 0 < b) : balanced b * chi b = b^2 := by
  have hl := log_pos hb.le
  unfold balanced chi
  rw [mul_comm (b^(3/4:ℝ)),← mul_assoc,div_mul_cancel₀ _ (by positivity),
    ← Real.rpow_add hb,show (5/4+3/4:ℝ) = 2 by norm_num,Real.rpow_two]

private theorem balanced_power (hb : 0 < b) (p q : ℝ) :
    (balanced b)^p * (Real.logb 2 (2+b))^q =
      b^((5/4)*p) * (Real.logb 2 (2+b))^(q-(1/4)*p) := by
  have hl := log_pos hb.le
  rw [balanced,Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hb.le,
    ← Real.rpow_mul hl.le,Real.rpow_sub hl]
  ring

theorem balanced_error (hb : 0 < b) :
    (balanced b)^(3/5:ℝ) * (Real.logb 2 (2+b))^(2/5:ℝ) = chi b := by
  rw [balanced_power hb,chi]
  norm_num

theorem balanced_width (hb : 0 < b) :
    (balanced b)^(4/5:ℝ) * (Real.logb 2 (2+b))^(1/5:ℝ) = b := by
  rw [balanced_power hb]
  norm_num

theorem balanced_le (hb : 2 ≤ b) : balanced b ≤ b^2 := by
  have hp : 1 ≤ b := by linarith
  refine (div_le_self (by positivity)
    (Real.one_le_rpow (log_one (show 0 ≤ b by linarith)) (by norm_num))).trans ?_
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)

theorem tile_log (hb : 2 ≤ b) (hx : 0 ≤ x) (hi : x ≤ 3*tile a b) :
    Real.logb 2 (2+x) ≤ 3*Real.logb 2 (2+b) := by
  have ht : tile a b ≤ b^2 := (min_le_right _ _).trans (balanced_le hb)
  have pow : 2+x ≤ (2+b)^3 := by nlinarith [show 0 ≤ b^3 by positivity]
  have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith) pow
  rw [Real.logb_pow] at log
  norm_num at log
  exact log

private theorem scale {u v p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p+q = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ 3*u) (hv : y ≤ 3*v) :
    x^p*y^q ≤ 3*(u^p*v^q) := by
  have u0 : 0 ≤ u := by linarith
  have v0 : 0 ≤ v := by linarith
  calc
    _ ≤ (3*u)^p*(3*v)^q :=
      mul_le_mul (Real.rpow_le_rpow hx hu hp) (Real.rpow_le_rpow hy hv hq)
        (Real.rpow_nonneg hy _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) u0,Real.mul_rpow (by norm_num) v0,
        mul_mul_mul_comm,← Real.rpow_add (by norm_num : (0:ℝ) < 3),sum,Real.rpow_one]

theorem psi_bound (hb : 2 ≤ b) (ha : b ≤ a) (lo : tile a b ≤ x) (hi : x ≤ 3*tile a b) :
    psi x ≤ 3 * min (psi (a+b)) (chi b) := by
  have hp : 0 < b := by linarith
  obtain ⟨h₁,h₂⟩ := tile_bounds hb ha
  have hx := hp.le.trans (h₁.trans lo)
  have log := tile_log hb hx hi
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  apply le_min
  · have big := log_mono hp.le (show b ≤ a+b by linarith)
    exact scale (by norm_num) (by norm_num) (by norm_num) hx (log_pos hx).le
      (by linarith) (by linarith)
  · rw [← balanced_error hp]
    exact scale (by norm_num) (by norm_num) (by norm_num) hx (log_pos hx).le
      (hi.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) log

theorem width_plus (hb : 2 ≤ b) (ha : b ≤ a) (lo : tile a b ≤ x) (hi : x ≤ 3*tile a b) :
    x^(4/5:ℝ) * (Real.logb 2 (2+x))^(1/5:ℝ) ≤ 3*b := by
  have hp : 0 < b := by linarith
  have hx := hp.le.trans ((tile_bounds hb ha).1.trans lo)
  calc
    _ ≤ 3*((balanced b)^(4/5:ℝ) * (Real.logb 2 (2+b))^(1/5:ℝ)) :=
      scale (by norm_num) (by norm_num) (by norm_num) hx (log_pos hx).le
        (hi.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) (tile_log hb hx hi)
    _ = _ := by rw [balanced_width hp]

theorem width (hb : 2 ≤ b) (ha : b ≤ a) (lo : tile a b ≤ x) (hi : x ≤ 3*tile a b) :
    x^(4/5:ℝ) * (Real.logb 2 x)^(1/5:ℝ) ≤ 3*b := by
  have two := hb.trans ((tile_bounds hb ha).1.trans lo)
  have hl : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by linarith)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)) (by norm_num))
    (by positivity)).trans (width_plus hb ha lo hi)

theorem excess (hb : 2 ≤ b) (ha : b ≤ a) (lo : tile a b ≤ x) (cut : tile a b < a) :
    b^2/(4*tile a b) ≤ psi x := by
  have hp : 0 < b := by linarith
  have ht := hp.trans_le (tile_bounds hb ha).1
  have hx := ht.trans_le lo
  have eq : tile a b = balanced b :=
    min_eq_right (le_of_not_ge fun h => cut.ne (min_eq_left h))
  have err : chi b ≤ psi x := by
    rw [← balanced_error hp]
    exact mul_le_mul (Real.rpow_le_rpow (by rw [← eq]; exact ht.le) (eq ▸ lo) (by norm_num))
      (Real.rpow_le_rpow (log_pos hp.le).le (log_mono hp.le ((tile_bounds hb ha).1.trans lo))
        (by norm_num)) (Real.rpow_nonneg (log_pos hp.le).le _) (by positivity)
  apply le_trans _ err
  rw [div_le_iff₀ (by positivity),eq,← balanced_mul hp]
  nlinarith [mul_nonneg (chi_nonneg hp.le) (show 0 ≤ balanced b by rw [← eq]; exact ht.le)]

theorem log_compare (hx : 2 ≤ x) :
    Real.logb 2 x ≤ Real.logb 2 (2+x) ∧ Real.logb 2 (2+x) ≤ 2*Real.logb 2 x := by
  refine ⟨Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith),?_⟩
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith : 0 < 2+x)
    (show 2+x ≤ x^2 by nlinarith)
  rw [Real.logb_pow] at e
  norm_num at e
  exact e

theorem log_le_psi (hx : 2 ≤ x) : Real.logb 2 (2+x) ≤ psi x := by
  have hp := log_pos (show 0 ≤ x by linarith)
  calc
    _ = (Real.logb 2 (2+x))^(3/5:ℝ) * (Real.logb 2 (2+x))^(2/5:ℝ) := by
      rw [← Real.rpow_add hp]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hp.le (log_le hx) (by norm_num)) (by positivity)

theorem log_le_chi (hb : 2 ≤ b) : Real.logb 2 (2+b) ≤ chi b := by
  have hp := log_pos (show 0 ≤ b by linarith)
  calc
    _ = (Real.logb 2 (2+b))^(3/4:ℝ) * (Real.logb 2 (2+b))^(1/4:ℝ) := by
      rw [← Real.rpow_add hp]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hp.le (log_le hb) (by norm_num)) (by positivity)

theorem log_error (hb : 0 ≤ b) (ha : b ≤ a) :
    Real.logb 2 (2+b) ≤ 2 + min (psi (a+b)) (chi b) := by
  rcases le_total b 2 with small|big
  · exact (log_small hb small).trans (le_add_of_nonneg_right
      (le_min (psi_nonneg (by linarith)) (chi_nonneg hb)))
  · exact (le_min ((log_mono hb (show b ≤ a+b by linarith)).trans (log_le_psi (by linarith)))
      (log_le_chi big)).trans (le_add_of_nonneg_left (by norm_num))

/-- With bounded middle side the entire shortest dimension can be
charged to the constant part of the error. -/
theorem small_excess {c B : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (hc : c ≤ b) (small : b ≤ B) :
    c ≤ B * (1 + min (psi (a+b)) (chi b)) :=
  (hc.trans small).trans (le_mul_of_one_le_right (hb.trans small)
    (le_add_of_nonneg_right (le_min (psi_nonneg (by linarith)) (chi_nonneg hb))))

end
end ThinMatmul.Aspect
