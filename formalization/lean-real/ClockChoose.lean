import LivePath
import Mathlib.Data.Nat.Choose.Basic

/-! Exact rank selection without generating Pascal's tree.
The meter records the number of scalar/list operations and the peak
integer operand, including products before division. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

namespace Unrank

structure Run (X : Type) where
  value : X
  ops : ℕ
  peak : ℕ

def rise : ℕ → ℕ → Run ℕ
  | n,0 => ⟨1,2,n+1⟩
  | n,k+1 =>
    let p := rise n k
    let u := p.value*(n-k)
    ⟨u / (k+1), p.ops+6, max p.peak (max (k+1) u)⟩

theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k with
    | zero => rfl
    | succ k => rw [bin,ih,ih,Nat.choose_succ_succ]

theorem rise_eq (n k : ℕ) : (rise n k).value = bin n k := by
  induction k with
  | zero => rw [rise,bin]
  | succ k ih =>
    simp only [rise,ih,bin_eq,← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos k)

theorem inside (n : ℕ) : n+1 ≤ 2^n := Nat.lt_two_pow_self

theorem peak_mul {x y : ℕ} (a : x ≤ 2^n) (b : y ≤ 2^n) :
    x*y ≤ 2^(n+n) := by rw [Nat.pow_add]; exact Nat.mul_le_mul a b

theorem broad (n : ℕ) : 2^n ≤ 2^(n+n) :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)

theorem rise_cost (n k : ℕ) (h : k ≤ n) :
    (rise n k).ops = 6*k+2 ∧ (rise n k).peak ≤ 2^(n+n) := by
  induction k with
  | zero => exact ⟨rfl,(inside n).trans (broad n)⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    simp only [rise,u,rise_eq,max_le_iff]
    refine ⟨by omega,v,?_,peak_mul (bin_le ..) ?_⟩
    · exact h.trans ((Nat.le_succ _).trans ((inside n).trans (broad n)))
    · exact (Nat.sub_le _ _).trans ((Nat.le_succ _).trans (inside n))

/-- Among the C(n+1,k+1) subsets, the first C(n,k) contain the
current root. Exact division determines this split point. -/
theorem left (n k : ℕ) :
    bin (n+1) (k+1) * (k+1) / (n+1) = bin n k := by
  simp only [bin_eq,← Nat.add_one_mul_choose_eq]
  exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)

def seek : (l : List I) → (n k rank count : ℕ) → Run (List I)
  | [],_,_,_,_ => ⟨[],2,1⟩
  | _::_,_,0,_,_ => ⟨[],2,1⟩
  | i::xs,n,k+1,r,c =>
    let numerator := c*(k+1)
    let a := numerator / n
    let height := max n numerator
    if r < a then
      let p := seek xs (n-1) k r a
      ⟨i::p.value, p.ops+9, max p.peak height⟩
    else
      let p := seek xs (n-1) (k+1) (r-a) (c-a)
      ⟨p.value, p.ops+10, max p.peak height⟩

end Unrank
end ThinMatmul.LiveCap.Computed
