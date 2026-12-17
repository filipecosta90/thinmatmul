import FlexScale

/-! Before the halfway point the error budget grows with the number
of spent intervals. Later roots remove the preceding error completely. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}

theorem Good.rebalance {Z : ℝ} (h : Good δ ρ L A B d s w i V T)
    (sc : Scale δ C K A B M) (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L)
    (shift : |Z-(z ρ d s V+(σ ρ d s w V-ρ)*(n d s w:ℝ))| ≤
      (C+1)*√((n d s w:ℝ)*L)) :
    |Z| ≤ A*√(L*(min (d+(s+n d s w)) (w-n d s w):ℕ)) := by
  have hn := (sc.room (s:=s) big wl l).1
  have np : 0 < (n d s w:ℝ) := Nat.cast_pos.mpr (by omega)
  have ap := zero_lt_one.trans_le sc.ap
  have lp := zero_lt_one.trans_le l
  have steer := mul_le_mul_of_nonneg_right sc.steer (sqrt_nonneg ((n d s w:ℝ)*L))
  unfold σ at shift
  split at shift
  next early =>
    rw [sub_self,zero_mul,add_zero] at shift
    have start : min (d+s) w = n d s w := by unfold n at *;omega
    have finish : min (d+(s+n d s w)) (w-n d s w) = 2*n d s w := by unfold n at *;omega
    have before := h.balance
    rw [start,mul_comm L] at before
    have g : 5/4*√((n d s w:ℝ)*L) ≤ √(L*(min (d+(s+n d s w)) (w-n d s w):ℕ)) := by
      rw [finish,Nat.cast_mul,Nat.cast_ofNat]
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
      linarith only [mul_pos np lp]
    have a := mul_le_mul_of_nonneg_left g ap.le
    rw [abs_le]
    constructor <;> linarith only [a,(abs_le.mp before).1,(abs_le.mp before).2,
      (abs_le.mp shift).1,(abs_le.mp shift).2,steer]
  next late =>
    have eq : z ρ d s V + (ρ-z ρ d s V/n d s w-ρ)*(n d s w:ℝ) = 0 := by
      field_simp
      ring
    rw [eq,sub_zero] at shift
    have next : n d s w ≤ min (d+(s+n d s w)) (w-n d s w) := by unfold n;omega
    apply shift.trans
    apply mul_le_mul (by linarith only [sc.steer,sc.cp]) _ (sqrt_nonneg _) ap.le
    apply sqrt_le_sqrt
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr next) lp.le


end ThinMatmul.Border.Flex
