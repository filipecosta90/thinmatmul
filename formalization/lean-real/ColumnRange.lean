import ColumnUniform

/-! Express the interval in the corollary with its own upper endpoint.
The ceiling and floor versions use the same estimate. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect
open Real (logb)
open Straight (MM)

theorem above {B : ℝ} (_hb : 1/2 ≤ B) :
    ∃ K : ℝ, ∀ β : ℝ, 1/2 ≤ β → β ≤ B →
      ∀ N : ℕ, 2 ≤ N → 2*max 1 B+2 ≤ logb 2 N →
      ∀ m : ℕ, m ≤ ⌈(N:ℝ)^β⌉₊ →
      ∃ P : MM N N m, P.Correct ∧ (P.work:ℝ) ≤
        (N:ℝ)^(1+β+1/(4*β) + K*(logb 2 (logb 2 N)/logb 2 N)^(2/5:ℝ)) := by
  obtain ⟨D,h⟩ := uniform_columns
  exact ⟨D*(1+4*max 1 B),fun β lo hi => h _ (le_max_left 1 B) β lo (hi.trans (le_max_right ..))⟩

end ThinMatmul.Aspect
