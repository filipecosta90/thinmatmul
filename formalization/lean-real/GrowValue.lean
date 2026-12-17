import GrowInductDef

/-! Occupation over the remaining independent reset tapes. The
success test uses the total duration, invariant under taking a step. -/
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

theorem range (B T : ℝ) (s : ℕ) (ns : List ℕ) :
    0 ≤ value B T s ns ∧ value B T s ns ≤ 1 := by
  unfold value
  constructor
  · rw [←Occupancy.multi_const ns 0]
    apply Occupancy.multi_mono
    intro u
    split <;> norm_num [Occupancy.multi_const]
  rw [←Occupancy.multi_const ns 1]
  apply Occupancy.multi_mono
  intro u
  split <;> norm_num [Occupancy.multi_const]

theorem future (B T : ℝ) (s n : ℕ) (ns : List ℕ) :
    value B T s (n::ns) = Occupancy.occupy (Tail.Toss.times n) false
      (fun u => value B (T+u) (s+n) ns) := by
  simp only [value,multi,List.sum_cons,Nat.cast_add,add_assoc]

theorem zero_stage {U B : ℝ} (h : Config δ R A Z D x ρ d) (a₀ : Line δ R A Z x ρ y d s w i J V T)
    (end_game : w < d)
    (price : (10*Z+4*(D+1)+2)*(ell x:ℝ)^3 + U ≤ Tail.Toss.κ ρ*B) :
    Earn K V J (size (right ρ y)) (size (goal ρ y + U))
      (value B T s [] - (4*(([]:List ℕ).length:ℝ)+2)*(1/x)) := by
  simp only [value,multi,List.sum_nil,List.length_nil,Nat.cast_zero,add_zero,mul_zero,zero_add]
  split
  · next paid => exact terminal h a₀ end_game price paid
  have xp : 0<x := by linarith [h.xp]
  exact free (by rw [zero_sub]; exact neg_nonpos.mpr (by positivity))

theorem next_credit (m : n ≤ w) :
    credit R x (i+1) (w-n) = credit R x i w - n - 151*R*x^2 := by
  rw [credit,credit,Nat.cast_sub m,Nat.cast_succ]
  ring

end ThinMatmul.Border.Grow
