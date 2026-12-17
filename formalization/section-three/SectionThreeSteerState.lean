import SectionThreeSteerFlexDef
import GrowInduct

/-! At a root boundary Δ is the sum of the logarithmic grid shifts.
The steering error subtracts Δ before comparing the current side with
the remaining budget. The width estimate charges the shifts explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ThinMatmul.Border.Grow.Steer
open Paired Real
open Fine (lg pow size prod pos mono right grid)
open Rate (ell)
open Tail.Toss (κ)
open Tail.Toss.Root (factor slope occupation Pass)
variable {δ R A Z D x ρ T Δ : ℝ} {d s w i J t : ℕ} {V W : Box}
    {a : Tail.Jobs} {b : List Bool}

def shift (L t : ℕ) : ℝ := t * logb 2 (grid L)

structure State (δ R A Z x ρ : ℝ) (d s w i : ℕ) (V : Box) (T Δ : ℝ) : Prop where
  balance : |Flex.deficit x ρ Δ w V| ≤ A*√((ell x:ℝ)*w)
  width : κ ρ*T-Z*i*(ell x:ℝ)^2-2*d-2 ≤ lg (V 0)+(2*ρ-1)*Flex.z ρ d s V
  lower : ∀ j, Flex.c δ*((d:ℝ)+s) ≤ lg (V j)
  pos : ∀ j, 0 < V j
  up : ∀ j, lg (V j) ≤ 5*((d:ℝ)+s)
  debit : 0 ≤ Δ ∧ Δ ≤ 10*R*i*(ell x:ℝ)^2

structure Line (δ R A Z x ρ : ℝ) (d s w i J : ℕ) (V : Box) (T Δ : ℝ) : Prop where
  state : State δ R A Z x ρ d s w i V T Δ
  time : i + (plan d s w).length ≤ 10*ell x
  rem : d ≤ 3*w
  eq : s+w = ⌊2*x-2*d⌋₊
  copies : pow (credit R (ell x) i w) ≤ J
  late : w ≤ d+s

theorem Line.count (l : Line δ R A Z x ρ d s w i J V T Δ) : (i:ℝ) ≤ 10*ell x := by
  exact_mod_cast (Nat.le_add_right ..).trans l.time

theorem unshift
    (dr : (t:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2)
    (ok : ∀ z ∈ a, 0 < z.1 ∧ 2*z.1 ≤ 1)
    (len : b.length = (Tail.moves a).length)
    (close : Close (grid (ell x)) t V W (scores a b)) :
    |lg (W 2)-lg (V 2)-Tail.bits a b (some false)-
      (Δ+shift (ell x) t-Δ)| ≤ 1/2 := by
  have h := (close (Global.rewardLeg (some false))).2.trans dr
  unfold scores Grid.debit at h
  rw [bits_score a ok b len (some false) none] at h
  simp only [show Global.rewardLeg (some false) = 2 from rfl, ite_eq_right (by decide : (2:Fin 3) ≠ 0)] at h
  unfold lg shift
  rw [add_sub_cancel_left,sub_right_comm]
  exact h

variable (h : Config δ R A Z D x ρ d) (l : Line δ R A Z x ρ d s w i J V T Δ)
include h l
theorem room (wl : d ≤ w) :
    let m := Flex.n d s w
    R*(ell x:ℝ)^3 ≤ m ∧ (m:ℝ) ≤ x ∧ 2 ≤ m ∧
    (m:ℝ)/2+ell x+2 ≤ credit R (ell x) i w - m ∧
    Sizes V (fun _ => Flex.c δ*m) (fun _ => 20*x) := by
  intro m
  have n₁ : d ≤ 3*m := by unfold m Flex.n;have := h.dp;omega
  have n₂ : 2*m ≤ w := by unfold m Flex.n;omega
  have n₃ : m ≤ d+s := min_le_left ..
  have sm : (s:ℝ)+w ≤ 2*x-2*d := by
    rw [←Nat.cast_add,l.eq]
    exact Nat.floor_le (by linarith [h.small,h.xp])
  have u : (d:ℝ) ≤ 3*m := by exact_mod_cast n₁
  have v : 2*(m:ℝ) ≤ w := by exact_mod_cast n₂
  have bigl := Fine.big h.hl
  have high := (mul_le_mul_of_nonneg_right h.high
    (show 0 ≤ (ell x:ℝ)^3 by positivity)).trans h.big
  have k := le_mul_of_one_le_left (show 0 ≤ (ell x:ℝ)^3 by positivity) h.rp
  have b := pow_le_pow_right₀ (show (1:ℝ)≤ell x by linarith) (by decide : 1≤(3:ℕ))
  rw [pow_one] at b
  refine ⟨?_,?_,by have := h.dp;omega,?_,?_⟩
  · linarith only [u,high,bigl,k,b]
  · linarith [Nat.cast_nonneg (α:=ℝ) s,Nat.cast_nonneg (α:=ℝ) d]
  · have z := mul_le_mul_of_nonneg_right l.count
      (show 0 ≤ 151*R*(ell x:ℝ)^2 by have := h.rp;positivity)
    unfold credit
    linarith only [u,v,high,bigl,k,b,z]
  intro j
  have e : 0 ≤ Flex.c δ := by have := h.sc.dp;unfold Flex.c;positivity
  have q : (m:ℝ) ≤ d+(s:ℝ) := by exact_mod_cast n₃
  exact ⟨l.state.pos j,(mul_le_mul_of_nonneg_left q e).trans (l.state.lower j),
    (l.state.up j).trans (by linarith [h.xp,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) w])⟩

end ThinMatmul.Border.Grow.Steer
end
