import TiltList

/-! The inputs to a base catalogue at a single aspect ratio. The
parameter d is bounded by n^5 even when the power is unbounded. -/
namespace ThinMatmul.BudgetTransfer
open ShortListScale SingleRun RunLoans

def BaseSupply (n C L : ℕ) (ρ : ℝ) : Prop :=
  ∀ d, Φ n ≤ d → d ≤ n^5 → ∃ a : Three n d 0, DimensionsAt ρ L a ∧
    Fits (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) ∧
    SmallSeeds a (actualCopies L a) (final L a 1) (final L a 2) (final L a 0)
      C (C*n) (padLimit n d 0 C)

theorem AdaptiveConstruction.base {δ : ℝ} {L C : ℕ} (h : AdaptiveConstruction δ L C) :
    ∃ N, ∀ n ≥ N, 513 ≤ n ∧ 2*(3*C+2+1) ≤ n ∧
      ∀ ρ : ℝ, δ ≤ ρ → ρ ≤ 1-δ → BaseSupply n C L ρ := by
  obtain ⟨N,g⟩ := h
  refine ⟨max N (max 513 (2*(3*C+2+1))),?_⟩
  intro n hn
  exact ⟨by omega,by omega,fun ρ h₀ h₁ => g n (by omega) ρ h₀ h₁ (by omega) 0 (by simp)⟩

end ThinMatmul.BudgetTransfer
