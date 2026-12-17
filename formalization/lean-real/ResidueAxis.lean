import ResiduePower
import ResidueFinish
import StartClear

/-! Bounded evaluation of the actual matrix powers in the X reader.
The result also identifies the numerator used by Replay.recover. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open Fourier (J)
open BudgetTransfer.AlgebraDots (coordinates)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M h n : ℕ} (hm : 0 < M) (p : Part M)

def pairSize (M : ℕ) := M*M + 2*M + 12

theorem small_reciprocal : (reciprocal p).size ≤ M+3 := by
  rw [reciprocal,size,size,size]
  have a := (Nat.log2_le_self _).trans (Nat.div_le_self M p.size)
  rw [Int.natAbs_natCast]
  omega

include hm in
theorem size_iterate (back : Bool) (n : ℕ) (i j : Fin p.size) :
    (iterate p back n i j).size ≤ (n+1)*pairSize M := by
  have le : p.size ≤ M := Nat.le_of_dvd hm (divides hm p)
  have lg (a : Fin p.size) : (a.val*j.val).log2 ≤ M*M :=
    (Nat.log2_le_self _).trans (Nat.mul_le_mul (a.isLt.le.trans le) (j.isLt.le.trans le))
  have cost := small_reciprocal p
  have scale := (Nat.log2_le_self _).trans le
  match n with
  | 0 =>
    rw [iterate]
    split <;> simp [size,pairSize]
  | 1 =>
    rw [iterate]
    have := lg (J i)
    have := lg i
    split <;> simp only [size,pairSize] <;> omega
  | n+2 =>
    have ih := size_iterate back n (J i) j
    rw [iterate,size,show n+2+1 = n+1+1+1 by omega,Nat.succ_mul,Nat.succ_mul]
    split
    · unfold pairSize at *
      omega
    · rw [size,Int.natAbs_natCast]
      unfold pairSize at *
      omega

theorem size_amplify (x : Expr M) (h : ℕ) :
    (amplify x h).size ≤ x.size + h*(M+2) := by
  induction h with
  | zero => simp [amplify]
  | succ h ih =>
    rw [amplify,size,size,Int.natAbs_natCast,Nat.succ_mul]
    have := Nat.log2_le_self M
    omega

def axisSize (M h : ℕ) :=
  M + M*(3*h) + (h+1)*pairSize M + h*(M+2)

theorem axis_entry (back : Bool) (le : n ≤ h) (i j : Fin p.size) :
    let x := cleared p back n h i j
    let y := ((lift hm p).entry back le i j).cleared
    let N := axisSize M h
    x.decode (shift (M*(3*h))) = coordinates (tower M).D y ∧
      x.Safe N (M*(3*h)) ∧ x.total N (M*(3*h)) ≤ cap N := by
  have s := (size_amplify (iterate p back n i j) h).trans
    (Nat.add_le_add_right ((size_iterate hm p back n i j).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1))) _)
  have hM : M ≤ axisSize M h := by unfold axisSize;omega
  have ht : M*(3*h) ≤ axisSize M h := by unfold axisSize;omega
  have hs : (cleared p back n h i j).size ≤ axisSize M h := by
    unfold cleared axisSize
    omega
  exact recover hm hM ht _ hs _ (cleared_eq hm p back le i j)
    (cleared_bits hm Nat.lt_two_pow_self.le p back le i j)

end ThinMatmul.IntegralAlgebra.Modular.Expr
