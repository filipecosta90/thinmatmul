import StoppedInput
import ListGeometry

/-! Bit budgets for the scalar gates on the three legs. Only the
vector maps pay for the number of factors in the tensor power. -/
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders

private theorem bit_floor {a m j : ℕ} {A : ℝ} (h : j ≤ 2^(a*m)) (cap : (a:ℝ) ≤ A) :
    j ≤ ⌊factor A m⌋₊ := by
  apply Nat.le_floor
  apply le_trans _ (raise_cost cap m)
  rw [factor,← Nat.cast_mul,Real.rpow_natCast]
  exact_mod_cast h

theorem bit_cost {n q t d C j : ℕ} (hn : 513 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (hj : j ≤ n^(3*C+2)) :
    let b := 2^(C*Φ n)
    let A := allowance (3*C+2)+5000
    b ≤ ⌊factor A (Φ n)⌋₊ ∧ b ≤ ⌊factor A q⌋₊ ∧
      (j+1)*(t+1)*(b+4*SmoothOrders.commonBits n+4) ≤ ⌊factor A q⌋₊ ∧
      b*t ≤ ⌊factor A q⌋₊ := by
  intro b A
  let a := 3*C+2
  have hq := p.many
  have low := p.large
  have tq : t ≤ q := by
    have h := p.shapes.2.2.2.2.1
    have := Nat.mul_le_mul_left t p.pos
    omega
  have large : (↑(a+C+17) : ℝ) ≤ A := by
    have h := (allow a).1
    change _ ≤ allowance a+5000
    have aux : (↑(a+C+17):ℝ) ≤ ↑(6*a+32:ℕ) := by
      exact_mod_cast (show a+C+17 ≤ 6*a+32 by unfold a; omega)
    push_cast at aux ⊢
    linarith
  have cap : (C:ℝ) ≤ A :=
    le_trans (by exact_mod_cast (show C ≤ a+C+17 by omega)) large
  have bc : b ≤ 2^(C*q) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left C hq)
  refine ⟨bit_floor (le_refl (2^(C*Φ n))) cap,bit_floor bc cap,?_⟩
  have jc : j+1 ≤ 2^((a+1)*q) := by
    have small : n ≤ 2^q := (Nat.le_trans low hq).trans Nat.lt_two_pow_self.le
    have jp : j ≤ 2^(a*q) := by
      rw [mul_comm,pow_mul]
      exact hj.trans (Nat.pow_le_pow_left small a)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show a*q+1 ≤ (a+1)*q by
      rw [Nat.add_mul a 1 q]; omega)
    rw [pow_succ] at this
    have : 0 < 2^(a*q) := Nat.pow_pos (by decide)
    omega
  have tc : t+1 ≤ 2^q := Nat.lt_of_le_of_lt tq Nat.lt_two_pow_self
  have vec : b+4*commonBits n+4 ≤ 2^((C+15)*q) := by
    have cb := (phi_bounds hn).2.2.trans (Nat.mul_le_mul_left 2456 hq)
    have lo : q ≤ 2^((C+1)*q) := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; omega))
    have hi : b ≤ 2^((C+1)*q) := bc.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right q (Nat.le_succ C)))
    have up := Nat.pow_le_pow_right (by decide : 0 < 2) (show (C+1)*q+14 ≤ (C+15)*q by
      rw [Nat.add_mul,Nat.add_mul]; omega)
    rw [pow_add] at up
    norm_num at up
    omega
  have all : (j+1)*(t+1)*(b+4*commonBits n+4) ≤ ⌊factor A q⌋₊ := by
    apply bit_floor _ large
    refine (Nat.mul_le_mul (Nat.mul_le_mul jc tc) vec).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.le_of_eq (congrArg (fun e : ℕ => (2:ℕ)^e) (by ring))
  refine ⟨all,le_trans ?_ all⟩
  rw [Nat.mul_comm b]
  exact Nat.mul_le_mul ((Nat.le_succ t).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    (by omega)

end ThinMatmul.BudgetTransfer
