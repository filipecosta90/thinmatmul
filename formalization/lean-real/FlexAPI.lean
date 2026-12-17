import FineScale
import TossRoot

/-! Steering an adaptive sequence of paired roots. Logarithms are measured
from the fixed target proportions, before removing any grid drift. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}

def n (d s w : ℕ) := min (d+s) (w/2)
def z (ρ : ℝ) (d s : ℕ) (V : Box) := lg (V 2)-ρ*(2*(d:ℝ)+s)
def σ (ρ : ℝ) (d s w : ℕ) (V : Box) :=
  if 3*n d s w < w then ρ else ρ-z ρ d s V/n d s w
def c (δ : ℝ) := δ^3/128

structure Good (δ ρ L A B : ℝ) (d s w i : ℕ) (V : Box) (T : ℝ) : Prop where
  balance : |z ρ d s V| ≤ A*√(L*(min (d+s) w:ℕ))
  area : |lg (V 1)+lg (V 2)-(2*(d:ℝ)+s)| ≤ B*i*L^2+2
  width : κ ρ*T-B*i*L^2-2 ≤ lg (V 0)+(2*ρ-1)*z ρ d s V
  lower : ∀ j, c δ*((d:ℝ)+s) ≤ lg (V j)

structure Scale (δ C K A B M : ℝ) : Prop where
  dp : 0 < δ
  du : δ ≤ 1/4
  cp : 1 ≤ C
  kp : 1 ≤ K
  ap : 1 ≤ A
  bp : 1 ≤ B
  mp : 9 ≤ M
  steer : 4*(C+1) ≤ A
  drift : 3*K^2 ≤ M
  clip : 3*(2*A)^2 ≤ δ^2*M
  lower : 3*(C+K) ≤ c δ*M
  loss : C+2*K+8*A*C+4*A^2 ≤ B

theorem scale (hd : 0 < δ) (hu : δ ≤ 1/4) (hc : 1 ≤ C) (hk : 1 ≤ K) :
    ∃ A B M : ℝ, Scale δ C K A B M := by
  let A := 4*(C+1)
  let B := C+2*K+8*A*C+4*A^2
  let M := 9 + 3*K^2 + 3*(2*A)^2/δ^2 + 3*(C+K)/c δ
  have cu := zero_lt_one.trans_le hc
  have ku := zero_lt_one.trans_le hk
  have a : 1 ≤ A := by unfold A; linarith
  have ap := zero_lt_one.trans_le a
  have cp : 0 < c δ := by unfold c; positivity
  have cl : 0 ≤ 3*(2*A)^2/δ^2 := by positivity
  have pl : 0 ≤ 3*(C+K)/c δ := by positivity
  have kl := sq_nonneg K
  refine ⟨A,B,M,hd,hu,hc,hk,a,?_,?_,le_rfl,?_,?_,?_,le_rfl⟩
  · unfold B
    linarith only [hc,hk,mul_pos ap cu,sq_nonneg A]
  · unfold M
    linarith only [kl,cl,pl]
  · unfold M
    linarith only [cl,pl]
  · rw [mul_comm (δ^2),← div_le_iff₀ (by positivity)]
    unfold M
    linarith only [kl,pl]
  · rw [mul_comm (c δ),← div_le_iff₀ cp]
    unfold M
    linarith only [kl,cl]

end ThinMatmul.Border.Flex
