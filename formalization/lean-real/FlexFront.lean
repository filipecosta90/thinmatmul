import FlexCorrect
import FlexBalance

/-! Numerical invariants at a root boundary, after accounting for
the grid errors on all three indices. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}

theorem Good.next_balance {f : ℝ} (h : Good δ ρ L A B d s w i V T)
    (sc : Scale δ C K A B M) (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L)
    (near : |f-σ ρ d s w V*n d s w| ≤ C*√(n d s w*L))
    (drift : |lg (W 2)-lg (V 2)-f| ≤ K*L^2) :
    |z ρ d (s+n d s w) W| ≤ A*√(L*(min (d+(s+n d s w)) (w-n d s w):ℕ)) := by
  apply h.rebalance sc big wl l
  have cost := (sc.absorb (s:=s) big wl l).1
  rw [abs_le]
  unfold z
  rw [Nat.cast_add]
  constructor <;> linarith only [cost,(abs_le.mp drift).1,(abs_le.mp drift).2,
    (abs_le.mp near).1,(abs_le.mp near).2]

theorem Good.next_area {f g : ℝ} (h : Good δ ρ L A B d s w i V T)
    (sc : Scale δ C K A B M)
    (total : g+f = n d s w)
    (row : |lg (W 1)-lg (V 1)-g| ≤ K*L^2)
    (col : |lg (W 2)-lg (V 2)-f| ≤ K*L^2) :
    |lg (W 1)+lg (W 2)-(2*(d:ℝ)+(↑(s+n d s w):ℝ))| ≤ B*(↑(i+1):ℝ)*L^2+2 := by
  rw [Nat.cast_add,Nat.cast_succ,abs_le]
  have step := mul_le_mul_of_nonneg_right sc.cost (sq_nonneg L)
  constructor <;> linarith only [step,total,(abs_le.mp h.area).1,(abs_le.mp h.area).2,
    (abs_le.mp row).1,(abs_le.mp row).2,(abs_le.mp col).1,(abs_le.mp col).2]

theorem Good.next_width {g f R : ℝ} (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M)
    (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L)
    (near : |f-σ ρ d s w V*n d s w| + |R-(n d s w:ℝ)/2| ≤ C*√(n d s w*L))
    (corr : |g+(2*σ ρ d s w V-1)*(f-σ ρ d s w V*n d s w)-κ (σ ρ d s w V)*R| ≤ C*L)
    (width : |lg (W 0)-lg (V 0)-g| ≤ K*L^2)
    (col : |lg (W 2)-lg (V 2)-f| ≤ K*L^2) :
    κ ρ*(T+R)-B*(↑(i+1):ℝ)*L^2-2 ≤ lg (W 0)+(2*ρ-1)*z ρ d (s+n d s w) W := by
  have dp := sc.dp
  have u : |2*ρ-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have v : |(2*ρ-1)*(lg (W 2)-lg (V 2)-f)| ≤ K*L^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) u).trans col
  have cp := zero_lt_one.trans_le sc.cp
  have ap := zero_lt_one.trans_le sc.ap
  have charge := mul_le_mul_of_nonneg_right sc.loss (sq_nonneg L)
  have price := mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith)
    (by positivity : 0 ≤ C+8*A*C+4*A^2)
  have gain := h.correct sc lo hi big wl l near corr
  have prior := h.width
  unfold z at prior ⊢
  rw [Nat.cast_succ,Nat.cast_add]
  linarith only [prior,gain,price,charge,(abs_le.mp width).1,(abs_le.mp v).1]

end ThinMatmul.Border.Flex
