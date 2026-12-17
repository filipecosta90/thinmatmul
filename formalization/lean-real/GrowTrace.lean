import GrowPay
import GrowSetup
import GrowSchedule
import FlexEnds
import OcMultiLaw

/-! Every branch carries its remaining log budget and a lower
bound on the number of identical copies. The next root uses at
most half the budget, even on the increasing part of the schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow
open Paired
universe u
open Fine (lg pow size prod pos mono)
open Real
open scoped Classical
variable {K : Type u} [Field K] {ι : Type} {F H B I t n r q d J m p k : ℕ}
    {τ ε α ρ D R : ℝ} {V W : Box}
    {L U : Gains} {a : Tail.Jobs} {g : Chunks}
variable {δ x y b E G Z ν c A : ℝ} {M P : ℕ}
variable {ℓ j s i w : ℕ} {C : ℝ}
open Fine (left right goal grid leak)
open Rate (ell)
open Tail.Toss.Root (factor slope occupation)
open Occupancy (multi)
variable {T : ℝ}

def credit (R L : ℝ) (i w : ℕ) := (w:ℝ) - i*(151*R*L^2)

structure Config (δ R A Z D x ρ : ℝ) (d : ℕ) : Prop where
  sc : Flex.Scale δ (factor δ) (12*R) A Z D
  endp : Flex.EndScale δ A Z D (1510*R)
  high : 20000*R ≤ D
  rp : 1 ≤ R
  lo : 2*δ ≤ ρ
  hi : ρ ≤ 1-2*δ
  xp : 128 ≤ x
  hl : 16 ≤ ell x
  big : D*(ell x:ℝ)^3 ≤ d
  cap : (d:ℝ) ≤ (D+1)*(ell x:ℝ)^3
  small : 16*(d:ℝ) ≤ x
  dp : 12 ≤ d

structure Line (δ R A Z x ρ y : ℝ) (d s w i J : ℕ) (V : Box) (T : ℝ) : Prop where
  good : Flex.Good δ ρ (ell x) A Z d s w i V T
  pos : ∀ j, 0 < V j
  up : ∀ j, lg (V j) ≤ 5*((d:ℝ)+s)
  time : i + (plan d s w).length ≤ 10*ell x
  rem : d ≤ 3*w
  eq : s+w = ⌊2*y-2*d⌋₊
  copies : pow (credit R (ell x) i w) ≤ J
  le : y ≤ x
  real_size : 128 ≤ y

variable (h : Config δ R A Z D x ρ d) (a₀ : Line δ R A Z x ρ y d s w i J V T)

theorem Line.count (a₀ : Line δ R A Z x ρ y d s w i J V T) : (i:ℝ) ≤ 10*ell x := by
  exact_mod_cast (Nat.le_add_right ..).trans a₀.time

theorem ell_log (x : ℝ) : logb 2 (2+x) ≤ ell x := Nat.le_ceil _
theorem ell_pow (hx : 128 ≤ x) : x ≤ pow (ell x) := by
  have y := mono (ell_log x)
  unfold Fine.pow at y
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at y
  linarith

include h a₀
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
    rw [←Nat.cast_add,a₀.eq]
    refine le_trans (Nat.cast_le.mpr (Nat.floor_mono (show 2*y-2*d ≤ 2*x-2*d by linarith [a₀.le]))) ?_
    exact Nat.floor_le (by linarith [h.small,h.xp])
  have u : (d:ℝ) ≤ 3*m := by exact_mod_cast n₁
  have v : 2*(m:ℝ) ≤ w := by exact_mod_cast n₂
  have l := Fine.big h.hl
  have high := (mul_le_mul_of_nonneg_right h.high
    (show 0 ≤ (ell x:ℝ)^3 by positivity)).trans h.big
  have k := le_mul_of_one_le_left (show 0 ≤ (ell x:ℝ)^3 by positivity) h.rp
  have b := pow_le_pow_right₀ (show (1:ℝ)≤ell x by linarith) (by decide : 1≤(3:ℕ))
  rw [pow_one] at b
  refine ⟨?_,?_,by have := h.dp;omega,?_,?_⟩
  · linarith only [u,high,l,k,b]
  · linarith [Nat.cast_nonneg (α:=ℝ) s,Nat.cast_nonneg (α:=ℝ) d]
  · have z := mul_le_mul_of_nonneg_right a₀.count
      (show 0 ≤ 151*R*(ell x:ℝ)^2 by have := h.rp;positivity)
    unfold credit
    linarith only [u,v,high,l,k,b,z]
  intro j
  have e : 0 ≤ Flex.c δ := by have := h.sc.dp;unfold Flex.c;positivity
  have q : (m:ℝ) ≤ d+(s:ℝ) := by exact_mod_cast n₃
  exact ⟨a₀.pos j,(mul_le_mul_of_nonneg_left q e).trans (a₀.good.lower j),
    (a₀.up j).trans (by linarith [h.xp,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) w])⟩

theorem terminal {U B : ℝ} (wu : w < d)
    (price : (10*Z+4*(D+1)+2)*(ell x:ℝ)^3 + U ≤ Tail.Toss.κ ρ*B)
    (paid : (s:ℝ)/2+B ≤ T) :
    Earn K V J (size (right ρ y)) (size (goal ρ y + U)) (1-2*(1/x)) := by
  have l := Fine.big h.hl
  have p := h.xp
  have kp := (Tail.Toss.kappa_range (ρ:=ρ) (by linarith [h.lo,h.sc.dp])
    (by linarith [h.hi,h.sc.dp])).1
  obtain ⟨wide,_,tiny,many⟩ := a₀.good.terminal h.sc h.endp h.lo h.hi h.big h.cap l
    p (ell_log x) a₀.count a₀.real_size a₀.rem wu a₀.eq
    (price.trans (mul_le_mul_of_nonneg_left (by linarith only [paid]) kp))
  refine finish (Fine.side_pos _) ((div_le_iff₀ (by linarith : 0<x)).mpr (by linarith)) wide tiny ?_
  rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < x)]
  refine (mul_le_mul many (ell_pow p) (by linarith) (mul_nonneg (Nat.cast_nonneg _) (pos _).le)).trans ?_
  rw [mul_assoc,←Fine.prod,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (mono ?_).trans a₀.copies
  have z := mul_le_mul_of_nonneg_right a₀.count
    (show 0 ≤ 151*R*(ell x:ℝ)^2 by have := h.rp;positivity)
  have u : (ell x:ℝ) ≤ (ell x:ℝ)^3 := by
    simpa using pow_le_pow_right₀ (show (1:ℝ)≤ell x by linarith) (by decide : 1≤(3:ℕ))
  unfold credit
  linarith only [u,z]

end ThinMatmul.Border.Grow
