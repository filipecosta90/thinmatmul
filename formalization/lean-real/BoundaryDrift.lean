import BoundaryEffect

/-! The only error when comparing the expected credits with the
greedy schedule is the discrepancy between (1-A)S and t. -/


set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail
open Real
noncomputable section
variable {l : List Move} {F G : Test}
variable {f x y t b m : ℝ}
open Gains (A B)
open RealScores (logarithm)
open TiltGains (law)
variable {ρ : ℝ} {s : Gains.State Bool ℝ}

def quota (f ρ : ℝ) (s : Gains.State Bool ℝ) : Mark → ℝ
  | none => f*s.b false true
  | some i => s.g i - f*(s.v i - law ρ i)

def bonus (j : Bool) (i : Mark) (t f : ℝ) (z : Mark) :=
  (1-A t f)*reward j t i z + A t f*reward j t i none

theorem delta (hs : ActualGains.Good s) (i : Mark) (j : Bool) (f t ρ : ℝ) :
    quota f ρ s i + avg f s (bonus j i t f) -
      quota f ρ (Gains.next logarithm (law ρ) s t j) i =
      (if i = some j then -1 else 1)*f*s.v (!j)*((1-A t f)*time t-t) := by
  have h : s.v true = 1-s.v false := by linarith [hs.1]
  rcases i with _|(_|_) <;> cases j <;>
    simp [quota,avg,bonus,reward,Gains.next,Gains.bit,Gains.update,time,h] <;> ring

theorem error (hs : ActualGains.Good s) (i : Mark) (j : Bool) (ρ : ℝ)
    (ht : 0 < t) (hu : 2*t ≤ 1) (hf : Range f) :
    |quota f ρ s i + avg f s (bonus j i t f) -
      quota f ρ (Gains.next logarithm (law ρ) s t j) i| ≤ 2*t^2 := by
  have r := rates ht hu hf
  obtain ⟨l,w,small⟩ := clock ht hu
  have a : 0 ≤ A t f := by linarith [r.1.1]
  have p : |(1-A t f)*time t-t| ≤ 2*t^2 := by
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul r.1.2 small (ht.trans_le l).le ht.le]
    · nlinarith [mul_nonneg a (ht.trans_le l).le]
  have v : 0 ≤ s.v (!j) ∧ s.v (!j) ≤ 1 := by
    cases j <;> simp only [Bool.not_false,Bool.not_true] <;>
      constructor <;> linarith [hs.1,hs.2.1,hs.2.2]
  have ff : 0 ≤ f := by linarith [hf.1]
  rw [delta hs,abs_mul,abs_mul,abs_mul,abs_of_nonneg v.1,abs_of_nonneg ff]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans p
  split <;> norm_num <;> nlinarith [hf.2,mul_le_mul_of_nonneg_left v.2 ff]

end
end ThinMatmul.Border.Tail
