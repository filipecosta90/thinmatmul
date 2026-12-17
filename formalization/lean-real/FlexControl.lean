import FlexScale

/-! The steering correction is charged only when the remaining
size is comparable to the length of the current root. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}

theorem Good.control (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M) (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) :
    |σ ρ d s w V-ρ| * (n d s w:ℝ) ≤ 2*A*√((n d s w:ℝ)*L) := by
  have ap := zero_lt_one.trans_le sc.ap
  unfold σ
  split
  · rw [sub_self,abs_zero,zero_mul]
    positivity
  next late =>
    have np : 0 < (n d s w:ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0<3) (sc.room big wl l).1)
    have eq : (ρ-z ρ d s V/n d s w-ρ)*(n d s w:ℝ) = -z ρ d s V := by
      field_simp
      ring
    have same := congrArg (fun x : ℝ => |x|) eq
    rw [abs_mul,abs_of_pos np,abs_neg] at same
    rw [same]
    have mn : min (d+s) w ≤ 4*n d s w := by omega
    have mn' : ((min (d+s) w:ℕ):ℝ) ≤ 4*(n d s w:ℝ) := by exact_mod_cast mn
    have cap : √(L*(min (d+s) w:ℕ)) ≤ 2*√((n d s w:ℝ)*L) := by
      have lp := zero_lt_one.trans_le l
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right mn' lp.le]
    exact h.balance.trans ((mul_le_mul_of_nonneg_left cap ap.le).trans_eq (by ring))

theorem Good.target (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M)
    (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) :
    δ ≤ σ ρ d s w V ∧ σ ρ d s w V ≤ 1-δ := by
  have dp := sc.dp
  have lp := zero_lt_one.trans_le l
  have np : 0 < (n d s w:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0<3) (sc.room big wl l).1)
  have le : |σ ρ d s w V-ρ| ≤ δ := by
    apply le_of_mul_le_mul_right ((h.control sc big wl l).trans ?_) np
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (sc.absorb (s:=s) big wl l).2.1 np.le]
  constructor <;> linarith only [lo,hi,(abs_le.mp le).1,(abs_le.mp le).2]

theorem Good.product (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M) (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) :
    |σ ρ d s w V-ρ| * √((n d s w:ℝ)*L) ≤ 2*A*L ∧
    (σ ρ d s w V-ρ)^2*(n d s w:ℝ) ≤ 4*A^2*L := by
  have np : 0 < (n d s w:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0<3) (sc.room big wl l).1)
  have lp := zero_lt_one.trans_le l
  have q := h.control sc big wl l
  constructor
  · have u := mul_le_mul_of_nonneg_right q (sqrt_nonneg ((n d s w:ℝ)*L))
    rw [mul_assoc (2*A),Real.mul_self_sqrt (by positivity)] at u
    exact le_of_mul_le_mul_right (by linarith only [u]) np
  · have u := pow_le_pow_left₀ (by positivity) q 2
    rw [mul_pow,mul_pow,sq_abs,sq_sqrt (by positivity)] at u
    exact le_of_mul_le_mul_right (by linarith only [u]) np

end ThinMatmul.Border.Flex
