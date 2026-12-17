import GlobalBorderGroups
import BorderBudget
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {c x y s n k ℓ d j t : ℕ} {C : ℝ} {z : Fin 3 → ℝ}
    {l : List ℕ}

def speed (c : ℕ) := 1024*c
def divisor (c : ℕ) := 64*speed c*c
def stop (c : ℕ) := 1024*divisor c
def toll (c : ℕ) := 128*divisor c
def wallet (c ℓ : ℕ) := 2*stop c*ℓ^2
def reserve (c ℓ : ℕ) := 2*toll c*ℓ^2
def price (c ℓ q : ℕ) := (100+c)*ℓ + 4*q + 1

def radix (ℓ : ℕ) := 2^(100*ℓ)
def capacity (ℓ : ℕ) := 2^(8*ℓ)
def exponentAt (c ℓ s d : ℕ) (z : Fin 3 → ℝ) (i : Fin 3) :=
  (wallet c ℓ:ℝ)+d+gain z i*s
def dots (c ℓ s d : ℕ) (z : Fin 3 → ℝ) : Box :=
  fun i => Aspect.side (exponentAt c ℓ s d z i)
def ask (c ℓ : ℕ) (z : Fin 3 → ℝ) (j : ℕ) (i : Fin 3) :=
  (speed c:ℝ)*ℓ*(gain z i*j+ℓ)
def packet (c ℓ : ℕ) (z : Fin 3 → ℝ) (j : ℕ) (i : Fin 3) :=
  Aspect.side (ask c ℓ z j i)

structure Account (z : Fin 3 → ℝ) (C : ℝ) (c ℓ s n d : ℕ) (l : List ℕ) : Prop where
  rate : 1≤C
  cover : C ≤ c
  bits : 8≤ℓ
  steady : stop c ≤ 2^ℓ
  valid : Refresh.Valid z
  time : s+n ≤ 2^ℓ
  enough : stop c * ℓ^2 ≤ n
  rich : price c ℓ l.length ≤ d
  finite : d ≤ reserve c ℓ
  lengths : Groups (divisor c*ℓ) s n l
  calls : l.length ≤ divisor c*ℓ^2

theorem cpos (h : 1≤C) (hi : C ≤ c) : 1 ≤ c := by exact_mod_cast h.trans hi

theorem rates (h : 1 ≤ c) : 1024 ≤ speed c ∧ c ≤ speed c ∧ speed c ≤ divisor c ∧
    divisor c ≤ toll c ∧ toll c ≤ stop c := by
  have f : 1024 ≤ speed c ∧ c ≤ speed c := by unfold speed;omega
  have p : speed c ≤ divisor c := by
    unfold divisor
    have := Nat.le_mul_of_pos_right (64*speed c) h
    omega
  exact ⟨f.1,f.2,p,by unfold toll;omega,by unfold toll stop;omega⟩

theorem radix_ge (h : 8≤ℓ) : 2≤radix ℓ := by
  exact Nat.le_self_pow (by omega : 100*ℓ ≠ 0) _

theorem log_bound (x : ℝ) :
    x ≤ logb 2 (Aspect.side x) := by
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) (low_side x)
  rwa [Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num)] at e

theorem log_bound_up (h : 0≤C) : logb 2 (Aspect.side C) ≤ C+1 := by
  have hp := side_pos C
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) (high_side h)
  rwa [Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num)] at e

theorem exponent_nonneg (h : Refresh.Valid z) (i : Fin 3) :
    0 ≤ exponentAt c ℓ s d z i := by
  unfold exponentAt
  have a := (gain_range h i).1
  positivity

theorem ask_nonneg (h : Refresh.Valid z) (i : Fin 3) : 0 ≤ ask c ℓ z j i := by
  unfold ask
  have a := (gain_range h i).1
  positivity

end ThinMatmul.Border.Global
