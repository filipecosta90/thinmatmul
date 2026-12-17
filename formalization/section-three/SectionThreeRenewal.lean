import SectionThreeArrivals
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5500
namespace ThinMatmul.Border.Refresh.Poisson
noncomputable section
open Real Finset MeasureTheory
open scoped Classical
variable {m n k : ℕ} {Z x y : Fin 3 → ℝ} {s t : List (Fin 3)} {i j o : Fin 3}
  {T d h u : ℝ} {ts : List ℝ} {f : (Fin 3 → ℝ) → ℝ}
/-! Summing the ordered arrivals restores the exact step probabilities.
Only a step with at least one point can change the occupation error. -/
open intervalIntegral
variable {C : Fin 3 → ℝ}

def room (x : Fin 3 → ℝ) (d : ℝ) (y : Fin 3 → ℝ) :=
  ∀ i, x i ≤ y i ∧ y i ≤ x i+d

theorem room_end (i : Fin 3) (x : Fin 3 → ℝ) (hd : 0 ≤ d) : room x d (bump i d x) := by
  intro j
  unfold bump
  split <;> constructor <;> linarith

theorem room_drop (i : Fin 3) (hu : 0 ≤ u) (_ud : u ≤ d)
    (e : room (bump i u x) (d-u) y) : room x d y := by
  intro j
  have p := e j
  unfold bump at p
  split at p <;> constructor <;> linarith

def avg (Z C : Fin 3 → ℝ) := ∑ j, Z j * C j

theorem avg_pos (hz : Valid Z) (cp : ∀ j, 0 ≤ C j) : 0 ≤ avg Z C :=
  sum_nonneg fun j _ => mul_nonneg (hz.1 j) (cp j)

theorem integrate_rate (d : ℝ) :
    (∫ t in (0:ℝ)..d, exp (d-t) - 1) = exp d - 1 - d := by
  rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable (fun t => exp (d-t)) MeasureTheory.volume 0 d)
    (intervalIntegrable_const),integral_comp_sub_left exp,sub_self,sub_zero,
    integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_exp t)
      (continuous_exp.intervalIntegrable _ _),exp_zero]
  simp

theorem after_hit (hf : Continuous f) (hz : Valid Z) (hd : 0 ≤ d) (o : Fin 3)
    (more : ∀ t ∈ Set.Icc 0 d, ∀ j,
      upto Z f j (bump o t x) (d+T-t) m ≤ C j + (exp (d-t)-1)*avg Z C) :
    (∑ j, Z j * ∫ t in (0:ℝ)..d, upto Z f j (bump o t x) (d+T-t) m) ≤
      (exp d-1)*avg Z C := by
  have a (j : Fin 3) := (upto_cont hf o j x Z (d+T) m).intervalIntegrable
    (μ:=MeasureTheory.volume) 0 d
  have b : Continuous (fun t => (exp (d-t)-1)*avg Z C) := by fun_prop
  have e (j : Fin 3) := integral_mono_on hd (a j) ((continuous_const.add b).intervalIntegrable 0 d)
    (fun t ht => more t ht j)
  refine (sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (e j) (hz.1 j))).trans ?_
  simp only [Pi.add_apply]
  simp_rw [intervalIntegral.integral_add intervalIntegrable_const (b.intervalIntegrable 0 d),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_mul_const,
    integrate_rate,mul_add]
  rw [sum_add_distrib,← sum_mul,hz.2,one_mul]
  simp_rw [mul_left_comm (Z _) d,←mul_sum]
  unfold avg
  exact le_of_eq (by ring)

theorem no_more (hz : Valid Z) (cp : ∀ j, 0 ≤ C j) (hd : 0 ≤ d) :
    0 ≤ (exp d-1)*avg Z C :=
  mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hd)) (avg_pos hz cp)

theorem first_hit (hz : Valid Z) (hf : Continuous f) (hd : 0 ≤ d)
    (cp : ∀ j, 0 ≤ C j) (o : Fin 3)
    (tail : ∀ y, room x d y → ∀ j, ∀ p ≤ m, upto Z f j y T p ≤ C j) :
    upto Z f o x (d+T) m ≤ C o + (exp d-1)*avg Z C := by
  induction m generalizing o x d with
  | zero =>
    have h := tail _ (room_end o x hd) o 0 le_rfl
    rw [upto_zero,bump_add] at h
    rw [upto_zero]
    exact h.trans (le_add_of_nonneg_right (no_more hz cp hd))
  | succ m ih =>
    rw [renewal hf]
    refine add_le_add (tail _ (room_end o x hd) o _ le_rfl) (after_hit hf hz hd o ?_)
    intro t ht j
    rw [show d+T-t = d-t+T by ring]
    exact ih (sub_nonneg.mpr ht.2) j fun y hy l p hp =>
      tail y (room_drop o ht.1 ht.2 hy) l p (by omega)

end
end ThinMatmul.Border.Refresh.Poisson
