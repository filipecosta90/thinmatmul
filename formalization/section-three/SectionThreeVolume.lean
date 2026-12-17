import SectionThreeSimplex
import SectionThreePoissonCounts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5500
namespace ThinMatmul.Border.Refresh.Poisson
noncomputable section
open Real Finset MeasureTheory
open scoped Classical
variable {m n k : ℕ} {Z x y : Fin 3 → ℝ} {s t : List (Fin 3)} {i j o : Fin 3}
  {T d h u : ℝ} {ts : List ℝ} {f : (Fin 3 → ℝ) → ℝ}
/-! Volumes of ordered points and the cuts used in the count match. -/
open intervalIntegral
theorem bump_add (i : Fin 3) (a b : ℝ) (x : Fin 3 → ℝ) :
    bump i b (bump i a x) = bump i (a+b) x := by
  funext j
  by_cases h : j = i <;> simp [bump,h,add_assoc]

theorem slice_cont (hf : Continuous f) (s : List (Fin 3)) (i : Fin 3) (x : Fin 3 → ℝ) (T : ℝ) :
    Continuous fun t => vol f s (bump i t x) (T-t) :=
  (vol_cont hf s).comp ((bump_cont i continuous_id continuous_const).prodMk
    (continuous_const.sub continuous_id))

theorem vol_pos (_hf : Continuous f) (pos : ∀ x, 0 ≤ f x)
    (s : List (Fin 3)) (x : Fin 3 → ℝ) (ht : 0 ≤ T) : 0 ≤ vol f s x T := by
  induction s generalizing x T with
  | nil => exact le_rfl
  | cons i s ih =>
    cases s with
    | nil => exact pos _
    | cons j s =>
      rw [vol]
      exact integral_nonneg ht fun u hu => ih _ (sub_nonneg.mpr hu.2)

theorem restrict_integral {g : ℝ → ℝ} (cg : Continuous g) (_a : 0 ≤ d) (b : d ≤ T)
    (pos : ∀ t ∈ Set.Icc d T, 0 ≤ g t) :
    (∫ t in (0:ℝ)..d, g t) ≤ ∫ t in (0:ℝ)..T, g t := by
  have e := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (cg.intervalIntegrable 0 d)
    (cg.intervalIntegrable d T)
  exact (le_add_of_nonneg_right (integral_nonneg b pos)).trans_eq e

def simplex (a : ℕ) (b : ℝ) := b^a / a.factorial

theorem simplex_cont (a : ℕ) : Continuous (simplex a) := by unfold simplex;fun_prop

theorem simplex_pos (a : ℕ) (h : 0 ≤ u) : 0 ≤ simplex a u := by unfold simplex;positivity

theorem integrate_simplex (a : ℕ) (b : ℝ) :
    (∫ t in (0:ℝ)..b, simplex a (b-t)) = simplex (a+1) b := by
  rw [integral_comp_sub_left, sub_self,sub_zero]
  have der (v : ℝ) : HasDerivAt (simplex (a+1)) (simplex a v) v := by
    unfold simplex
    convert (hasDerivAt_pow (a+1) v).div_const (((a+1).factorial:ℕ):ℝ) using 1
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => der v) ((simplex_cont a).intervalIntegrable _ _)]
  simp [simplex]

theorem extend (hf : Continuous f) (pos : ∀ x, 0 ≤ f x) (ne : s ≠ [])
    (a : 0 ≤ d) (b : d ≤ T) :
    (∫ t in (0:ℝ)..d, vol f s (bump i t x) (T-t)) ≤ vol f (i::s) x T := by
  cases s with
  | nil => contradiction
  | cons j s =>
    rw [vol]
    exact restrict_integral (slice_cont hf _ _ _ _) a b fun _ h =>
      vol_pos hf pos _ _ (sub_nonneg.mpr h.2)

end
end ThinMatmul.Border.Refresh.Poisson
