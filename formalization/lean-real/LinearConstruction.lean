import LiveFinish

/-! # The three-run construction for equal outer exponents and zero tilt

The window simulation supplies the linear grade bound for the stopped
list. The resulting integral formula is fixed before the field or the
batch sizes are chosen. This gives a second proof at fixed width.
-/
namespace ThinMatmul.BudgetTransfer
open Real ShortListScale SingleRun Filter
noncomputable section
universe u
variable {β η : ℝ}

/-- For each reserved order, the same routed splits work on the
retained rows and on the two companion inputs. -/
theorem window_evaluation : WindowEvaluation :=
  LiveChart.evaluate (LiveChart.Front.routed LiveChart.Front.crossing)

/-- The concrete first-input reader and its two companion maps have
the reserved orders, dimensions and costs, with ℓ ∑ τᵢ ≤ Cn. -/
theorem linear_construction : Construction :=
  construction_of_windows window_evaluation

/-- H.1 for equal long sides and zero tilt, including the list of
first forms, the integer identity and all three evaluation costs. -/
theorem symmetric_list :
    ∃ (K : ℕ) (A : ℝ) (start : ℕ), 0 < K ∧ 0 ≤ A ∧
      ∀ n ≥ start, ∀ q ≥ Φ n, ∃ F : Formula, F.Valid ∧
        Shape n q F.I F.x F.y F.k A ∧ Dots n q F.x F.y F.k A ∧
        |logb 2 F.I - 2*K*q*scale n| ≤ A*q ∧ PlainCosts n q A F.list :=
  symmetric linear_construction

theorem linear_budgets : IntegralBudgets :=
  symmetric_budgets linear_construction

/-- Lemma 3.1, using the three-run formula. -/
theorem three_run_short (hη : 0 < η) (half : η < 1/2) :
    ∃ (c W : ℝ), 0 < c ∧ 0 < W ∧
    ∀ᶠ L : ℝ in atTop, ∃ F : Formula, Short.{u} η L c W F :=
  ShortListScale.short_list linear_budgets hη half

/-- Theorem 1.1 by grouping the copies of the integral formula. -/
theorem three_run_fixed (h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (ξ : ℝ) (W R : ℕ), 0 < ξ ∧ ∀ (L : Type u) [Field L] (N : ℕ), 2 ≤ N →
      ∃ p : GroupedWidth.Program L N ⌊(N:ℝ)^β⌋₊, p.Correct ∧ p.work ≤ W*N^2 ∧
        (p.products:ℝ) ≤ (N:ℝ)^2*(1+R*(N:ℝ)^(-ξ)) :=
  symmetric_fixed linear_construction h₀ hβ

end
end ThinMatmul.BudgetTransfer
