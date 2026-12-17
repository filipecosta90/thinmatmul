import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ThinMatmul.FixedConstruction

/-!
# Analytic parameters over the real numbers

This optional project instantiates the ordered-field arguments of
the core development. The coefficient field of the matrix algorithm
is independent of this ordered field.
-/
namespace ThinMatmul.RealScores
universe u

noncomputable def logarithm : Gains.Log ℝ where
  ln := Real.log
  quotient _ _ hx hy := Real.log_div (ne_of_gt hx) (ne_of_gt hy)
  upper _ hx := Real.log_le_sub_one_of_pos hx

noncomputable def exponential : WeightedScan.Exponential ℝ where
  e := Real.exp
  zero := Real.exp_zero
  add := Real.exp_add
  mono := Real.exp_le_exp_of_le
  nonneg := Real.exp_nonneg

theorem localBounds : GradedMoments.LocalBounds exponential where
  lower x _ _ := by
    change 1 + x ≤ Real.exp x
    rw [add_comm]
    exact Real.add_one_le_exp x
  upper x lo hi := by
    change Real.exp x ≤ 1 + x + x^2
    have bound : Real.exp x - 1 - x ≤ x^2 :=
      (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨lo,hi⟩))
    rw [sub_le_iff_le_add',sub_le_iff_le_add'] at bound
    rw [add_assoc]
    exact bound

theorem witnesses :
    ∃ (_ : Gains.Log ℝ) (e : WeightedScan.Exponential ℝ), GradedMoments.LocalBounds e :=
  ⟨logarithm,exponential,localBounds⟩


/-- The finite seed formula, with no analytic parameters. -/
theorem finite_formula : FixedExponent.Lemma31.{u} :=
  FixedConstruction.finite_formula logarithm exponential localBounds

/-- For every rational exponent p/q below one half, all m with
m^q ≤ N^p satisfy the stated work and product bounds over every field. -/
theorem fixed_exponent {p q : ℕ} (beta : 2*p < q) :
    ∃ e W R : ℕ, 0 < e ∧
    ∀ (K : Type u) [Lean.Grind.Field K] (N m : ℕ), 0 < N → m^q ≤ N^p →
    ∃ (C : FiniteFormula.Certificate .work K N m FixedExponent.t (4*p)) (r : ℕ),
      C.Correct ∧ 0 < r ∧ N ≤ r^e ∧
      C.products*r ≤ N*N*(r + R) ∧ C.work ≤ W*(N*N) :=
  FixedConstruction.fixed_exponent logarithm exponential localBounds beta

end ThinMatmul.RealScores
