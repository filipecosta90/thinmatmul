import GroupRefreshGlobal
import GlobalBorderAll

/-! Appendix C, Theorem on all shapes, instantiated with the
finite refresh proof of the gain lemma. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border
open Real Aspect
universe u

theorem all_shapes (K : Type u) [Field K] {A B C : ℕ}
    (pos : 0 < C) (bc : C ≤ B) (ab : B ≤ A) :
    let a := logb 2 A
    let b := logb 2 B
    let c := logb 2 C
    ∃ r : ℕ, Ranked r (multiplication K A B C) ∧
      (r:ℝ) ≤ 2^(exponent a b c + Global.absolute*(logb 2 (2+b))^2) :=
  Global.border_rank Refresh.global_mass K pos bc ab

theorem square_bound (K : Type u) [Field K] (N : ℕ) (big : 2 ≤ N) :
    ∃ r : ℕ, Ranked r (multiplication K N N N) ∧
      (r:ℝ) ≤ (N:ℝ)^(9/4:ℝ) * 2^(Global.absolute*(logb 2 (2+logb 2 N))^2) :=
  Global.border_square Refresh.global_mass K N big

end ThinMatmul.Border
end
