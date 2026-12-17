import FlexAPI

/-! Every root is long enough for the drift and prefix losses to fit. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}

theorem Scale.room (sc : Scale δ C K A B M) (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) :
    3 ≤ n d s w ∧ M*L^3 ≤ 3*(n d s w:ℝ) := by
  have cube := one_le_pow₀ (n:=3) l
  have dl : 9 ≤ (d:ℝ) := le_trans sc.mp
    ((le_mul_of_one_le_right (by linarith [sc.mp]) cube).trans big)
  have dp : 9 ≤ d := by exact_mod_cast dl
  have low : d ≤ 3*n d s w := by unfold n; omega
  exact ⟨by omega,big.trans (by exact_mod_cast low)⟩

theorem Scale.absorb (sc : Scale δ C K A B M) (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) :
    K*L^2 ≤ √((n d s w:ℝ)*L) ∧
      (2*A)^2*L ≤ δ^2*n d s w ∧
      (C+K)*L^2 ≤ c δ*n d s w := by
  have main := (sc.room (s:=s) big wl l).2
  have lp := zero_lt_one.trans_le l
  have mp := lt_of_lt_of_le (by norm_num : (0:ℝ)<9) sc.mp
  have upper (a : ℕ) (ha : a ≤ 3) : M*L^a ≤ 3*(n d s w:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l ha) mp.le).trans main
  refine ⟨?_,?_,?_⟩
  · have h : K^2*L^3 ≤ n d s w := by
      linarith only [main,mul_le_mul_of_nonneg_right sc.drift (by positivity : 0 ≤ L^3)]
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h lp.le]
  · have h := upper 1 (by decide)
    rw [pow_one] at h
    linarith only [mul_le_mul_of_nonneg_right sc.clip lp.le,
      mul_le_mul_of_nonneg_left h (sq_nonneg δ)]
  · have dp := sc.dp
    have cp : 0 ≤ c δ := by unfold c; positivity
    linarith only [mul_le_mul_of_nonneg_right sc.lower (sq_nonneg L),
      mul_le_mul_of_nonneg_left (upper 2 (by decide)) cp]

theorem Scale.gain (sc : Scale δ C K A B M) (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) :
    c δ*(n d s w:ℝ) ≤ Tail.Toss.Root.slope δ*n d s w - C*L - K*L^2 := by
  have cap : 2*c δ ≤ Tail.Toss.Root.slope δ := by
    unfold c Tail.Toss.Root.slope
    linarith only [mul_le_mul_of_nonneg_left sc.du (sq_nonneg δ),sq_nonneg δ]
  have inc := mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith)
    (zero_le_one.trans sc.cp)
  linarith only [(sc.absorb (s:=s) big wl l).2.2,inc,
    mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) (n d s w))]

theorem Scale.cost (sc : Scale δ C K A B M) : 2*K ≤ B := by
  linarith only [sc.loss,sc.cp,mul_pos (zero_lt_one.trans_le sc.ap)
    (zero_lt_one.trans_le sc.cp),sq_nonneg A]

end ThinMatmul.Border.Flex
