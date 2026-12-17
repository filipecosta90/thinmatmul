import FlexEndsWidth

/-! Terminal dimensions for the adaptive recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}
open Fine (pow size goal left right)
variable {x y E u : ℝ}

theorem Good.terminal (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M)
    (endp : EndScale δ A B M E) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (cap : (d:ℝ) ≤ (M+1)*L^3) (l : 16 ≤ L)
    (xp : 128 ≤ x) (log : logb 2 (2+x) ≤ L) (time : (i:ℝ) ≤ 10*L)
    (yp : 128 ≤ y) (wl : d ≤ 3*w) (wu : w < d) (eq : s+w=⌊2*y-2*d⌋₊)
    (paid : (10*B+4*(M+1)+2)*L^3 + u ≤ κ ρ*(T-(s:ℝ)/2)) :
    size (goal ρ y + u) ≤ V 0 ∧
      (V 1:ℝ) ≤ (1/x)*size (left ρ y) ∧
      (V 2:ℝ) ≤ (1/x)*size (right ρ y) ∧
      (size (right ρ y):ℝ) ≤ V 2 * pow ((w:ℝ)-(E+1)*L^3) := by
  obtain ⟨a,b,t⟩ := h.end_logs sc endp lo hi big l time wl eq
  have dp := sc.dp
  have rp : 0 < ρ := by linarith
  have yy : 0 < y := by linarith
  refine ⟨?_,small_side (h.nonempty sc big l 1) xp log a,
    small_side (h.nonempty sc big l 2) xp log b,
    opposite (h.nonempty sc big l 2) t (by unfold right;positivity)⟩
  exact h.wide sc endp lo hi big l time wl eq cap wu paid

end ThinMatmul.Border.Flex
