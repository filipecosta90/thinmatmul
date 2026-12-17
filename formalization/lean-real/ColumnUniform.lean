import StraightFinal
import StraightBuild

/-! Corollary 1.2, with an arbitrary integer column count up to the
ceiling. The same constant works across the closed interval, including
the endpoint 1/2, and on every fixed larger compact interval. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect
open Real (logb)
open Straight (MM)

theorem uniform_columns :
    ∃ D : ℝ, ∀ C : ℝ, 1 ≤ C → ∀ β : ℝ, 1/2 ≤ β → β ≤ C →
      ∀ N : ℕ, 2 ≤ N → 2*C+2 ≤ logb 2 N →
      ∀ m : ℕ, m ≤ ⌈(N:ℝ)^β⌉₊ →
      ∃ P : MM N N m, P.Correct ∧ (P.work:ℝ) ≤
        (N:ℝ)^(1+β+1/(4*β) + D*(1+4*C)*(logb 2 (logb 2 N)/logb 2 N)^(2/5:ℝ)) := by
  obtain ⟨D,run⟩ := fixed_shapes
  refine ⟨D,?_⟩
  intro C hc β lo hi N hn big m cap
  have p : 0 < β := by linarith
  have e : Shape.omega 1 1 β = 1+β+1/(4*β) := by
    rw [Shape.omega_columns p]
    split
    · rw [show β=1/2 by linarith]
      norm_num
    · rfl
  have one : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have result := run C hc 1 1 β zero_lt_one zero_lt_one p ⟨hc,hc,hi⟩ N one big
  rw [e,Real.rpow_one,Nat.ceil_natCast] at result
  obtain ⟨P,ok,bound⟩ := result
  obtain ⟨valid,_,eq⟩ := P.cropCode_spec ok le_rfl le_rfl cap
  exact ⟨_,valid,eq.symm ▸ bound⟩

end ThinMatmul.Aspect
