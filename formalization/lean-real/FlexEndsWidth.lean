import FlexEndsSides

/-! The required occupation surplus depends on the parameters alone.
The same width estimate also accommodates a further additive gain u. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}
open Fine (pow size goal left right)
variable {x E : ℝ}

theorem Good.wide {u : ℝ} (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M)
    (endp : EndScale δ A B M E) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (l : 16 ≤ L) (time : (i:ℝ) ≤ 10*L)
    (wl : d ≤ 3*w) (eq : s+w=⌊2*x-2*d⌋₊)
    (cap : (d:ℝ) ≤ (M+1)*L^3) (wu : w < d)
    (paid : (10*B+4*(M+1)+2)*L^3 + u ≤ κ ρ*(T-(s:ℝ)/2)) :
    size (goal ρ x + u) ≤ V 0 := by
  have dp := sc.dp
  have rl : 0 ≤ ρ := by linarith
  have ru : ρ ≤ 1 := by linarith
  have kp := Tail.Toss.kappa_range rl ru
  have wp : (w:ℝ) ≤ d := by exact_mod_cast wu.le
  have room := (window eq (sc.remain big l wl)).2
  have small : x-(s:ℝ)/2 ≤ 2*(M+1)*L^3 := by
    have cube := one_le_pow₀ (n:=3) (show 1 ≤ L by linarith)
    have one : 1 ≤ (M+1)*L^3 :=
      one_le_mul_of_one_le_of_one_le (by linarith [sc.mp]) cube
    linarith only [room,wp,cap,one]
  have lp : 0 < L := by linarith
  have mp : 0 < M := by linarith [sc.mp]
  have loss : κ ρ*(x-(s:ℝ)/2) ≤ 2*(M+1)*L^3 :=
    (mul_le_mul_of_nonneg_left small kp.1).trans
      (mul_le_of_le_one_left (by positivity) kp.2)
  obtain ⟨a,_,b⟩ := h.finish sc endp big l wl time
  have f : |2*ρ-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have zcap : (2*ρ-1)*z ρ d s V ≤ (M+1)*L^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    have dcap := mul_le_mul_of_nonneg_right sc.du (Nat.cast_nonneg (α:=ℝ) w)
    exact (mul_le_of_le_one_left (abs_nonneg _) f).trans
      (a.trans (by linarith only [dcap,wp,cap,Nat.cast_nonneg (α:=ℝ) w]))
  apply Fine.small_power (h.nonempty sc big l 0)
  change κ ρ*x+u ≤ lg (V 0)
  linarith only [h.width,paid,zcap,b,loss,show 0 ≤ (M+1)*L^3 by positivity]

end ThinMatmul.Border.Flex
