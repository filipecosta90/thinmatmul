import GlobalBorderCore
import BorderPlay
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {a b c x y D : ℝ}


theorem complete (law : Mass) (K : Type u) [Field K] : Core K (loss 4096) (cutoff 4096) := by
  apply full
  intro ℓ z lg s n d l h w hw
  obtain ⟨o,ys,len,fav⟩ := h.mass law lg
  exact Dyad.play h.paid (diag K 1) (transfer 4096 ℓ l.length w d) _ _ o ys len fav
    (h.bank w) (h.pay hw)

def absolute := constant (loss 4096) (cutoff 4096)

theorem absolute_pos : 0 < absolute := by
  unfold absolute constant
  positivity

theorem border_rank (law : Mass) (K : Type u) [Field K] {A B C : ℕ}
    (pos : 0<C) (bc : C≤B) (ab : B≤A) :
    let a := logb 2 A
    let b := logb 2 B
    let c := logb 2 C
    ∃ r : ℕ, Ranked r (multiplication K A B C) ∧
      (r:ℝ) ≤ 2^(exponent a b c + absolute * (logb 2 (2+b))^2) :=
  (complete law K).dimensions (Nat.cast_nonneg _) pos bc ab

theorem border_square (law : Mass) (K : Type u) [Field K] (N : ℕ) (big : 2≤N) :
    ∃ r : ℕ, Ranked r (multiplication K N N N) ∧
      (r:ℝ) ≤ (N:ℝ)^(9/4:ℝ) * 2^(absolute * (logb 2 (2+logb 2 N))^2) :=
  (complete law K).square (Nat.cast_nonneg _) N big

end ThinMatmul.Border.Global
