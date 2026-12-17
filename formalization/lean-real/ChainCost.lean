import ChainAddresses

/-! Account for parking copies and loading all three initial arrays. -/
namespace ThinMatmul.ChainRows
open BudgetTransfer (VectorLoad bitCap factor)
open IntegralAlgebra (K Prepared)
open Layer.Sparse (vectorCost)
open Population (ell)
open ShortListScale (Φ)
noncomputable section
variable {m n d C Q M a : ℕ} {hm : 0 < m} {w : Limit}

structure Paid (n d C Q : ℕ) (w : Limit) : Prop where
  wide : Prepared.cap n ≤ Q
  depth : w.steps ≤ n^(C/2)
  grade : w.grade * ell n ≤ C/2*n
  vector : 2*(3*(Q+1)*(w.steps+2*d)) ≤ 2^((C/2)*d)
  power : 3*w.power ≤ bitCap n (C/2)

theorem Paid.work {X Y T U : Type} {f : X → T → K hm} {g : Y → U → K hm}
    {l : VectorLoad hm _ _ f (Prepared.cap n)} {r : VectorLoad hm _ _ g (Prepared.cap n)}
    (h : Paid n d C Q w) (lx : l.slots.size = a) (rx : r.slots.size = a)
    (lp : l.Q = Q) (rp : r.Q = Q) (lt : l.program.length ≤ w.steps)
    (rt : r.program.length ≤ w.steps) :
    ((l.cost d + r.cost d : ℕ) : ℝ) ≤ a * factor (C/2) d := by
  have bound : l.cost d + r.cost d ≤ a * 2^((C/2)*d) := by
    simp only [VectorLoad.cost,vectorCost,lx,rx,lp,rp,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have hv := h.vector
    rw [two_mul,← Nat.mul_add] at hv
    exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right lt _)
      (Nat.add_le_add_right rt _))) hv
  have fee := Nat.cast_le (α:=ℝ) |>.mpr bound
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at fee
  refine fee.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [factor,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by
    have z : ((C/2:ℕ):ℝ)*2 ≤ C := by exact_mod_cast (Nat.div_mul_le_self C 2)
    linarith) (by positivity)

private theorem exp_size (hd : n ≤ d) (M : ℕ) : n^M ≤ 2^(M*d) := by
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (hd.trans (Nat.lt_two_pow_self).le) _

theorem allowance (hn : 513 ≤ n) (hd : n ≤ d) (hm : 2 ≤ M) (hc : 2*M+8 ≤ C/2)
    (ht : w.steps ≤ n^M) (hg : w.grade*ell n ≤ M*n) (hp : w.power ≤ bitCap n M) :
    Paid n d C (2^(M*d)) w := by
  have pos : 0 < d := by omega
  have power : 0 < 2^(M*d) := Nat.two_pow_pos _
  have more := Nat.mul_le_mul_right d hm
  have scale : 2^n + 2^n / n^20 ≤ 2^(M*d) := by
    have lt := Nat.div_le_self (2^n) (n^20)
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ M*d by omega)
    rw [pow_succ] at big
    omega
  refine ⟨scale,ht.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    hg.trans (Nat.mul_le_mul_right _ (by omega)),?_,?_⟩
  · have len := ht.trans (exp_size hd M)
    have dn := (Nat.lt_two_pow_self (n:=d)).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ M*d by omega))
    have h := Nat.mul_le_mul (show 2^(M*d)+1 ≤ 2 * 2^(M*d) by omega)
      (show w.steps+2*d ≤ 3 * 2^(M*d) by omega)
    have e := Nat.mul_le_mul_right d hc
    rw [Nat.add_mul,Nat.mul_assoc] at e
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 6+(M*d+M*d) ≤ C/2*d by omega))
    rw [pow_add,pow_add]
    nlinarith
  · have u := Nat.mul_le_mul_right (Φ n) (show M+2 ≤ C/2 by omega)
    rw [Nat.add_mul] at u
    have := (BudgetTransfer.phi_bounds hn).1
    unfold bitCap at *
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show M*Φ n+2 ≤ C/2*Φ n by omega))
    rw [pow_add]
    omega

end
end ThinMatmul.ChainRows
