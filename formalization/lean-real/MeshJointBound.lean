import StraightAlgebraDebitCoeffs

/-! Bound the widths of all intermediate integer coefficients, including
unreduced combinations and arbitrary partial correction sums. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.Aspect.Mesh.JointTable
open SmoothOrders IntegralPlain BudgetTransfer.Flat
variable {n k : ℕ}

def Widths (m p : choices n → ℕ) (k : ℕ) :=
  let f := fun i => m i ^ p i
  let c := (Select.joint f (indices n)).2
  let a : ℤ := f (Select.binary n)
  let w := combineBits n k
  (∀ l : List (choices n), l.length ≤ (choices n).card →
    ∀ i, ((Select.joint f l).2 i).natAbs ≤ 2^(jointBits n k)) ∧
  (∀ s : Finset (choices n), (∑ j ∈ s, (f j : ℤ)*(c j/a)).natAbs < 2^w) ∧
  (∀ i, (Select.coefficients m p i).natAbs < 2^w)

theorem control (m p : choices n → ℕ)
    (num : ∀ i, 0 < m i ^ p i ∧ m i ^ p i < 2^k) : Widths m p k := by
  unfold Widths
  intro f c a w
  change ∀ i, 0 < f i ∧ f i < 2^k at num
  have eq : (indices n).length = (choices n).card := by simp [indices]
  have raw (l : List (choices n)) (small : l.length ≤ (choices n).card) (i : choices n) :
      ((Select.joint f l).2 i).natAbs ≤ 2^(jointBits n k) :=
    ((Select.joint_size f l num).2 i).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ small))
  let e := k+jointBits n k+(choices n).card
  have piece (j : choices n) :
      ((f j:ℤ)*(c j / a)).natAbs ≤ 2^(k + jointBits n k) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul (num j).2.le ((Int.natAbs_ediv_le_natAbs _ _).trans
      (raw _ eq.le j))
  have part (s : Finset (choices n)) :
      (∑ j ∈ s, (f j:ℤ)*(c j / a)).natAbs ≤ 2^e := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_card_nsmul s _ _ (fun i _ => piece i)) ?_
    rw [smul_eq_mul]
    unfold e
    rw [pow_add _ _ (choices n).card,mul_comm]
    exact Nat.mul_le_mul_left _ ((Finset.card_le_univ s).trans (by simpa using (Nat.lt_two_pow_self (n:=(choices n).card)).le))
  have gap : 2^e + 2^e < 2^w := by
    change _ < 2^(e+2)
    rw [pow_succ,pow_succ]
    have := Nat.two_pow_pos e
    omega
  refine ⟨raw,fun s => (part s).trans_lt (lt_of_le_of_lt (Nat.le_add_right ..) gap),?_⟩
  intro i
  change (c i % a + if i = Select.binary n then ∑ j, (f j:ℤ)*(c j / a) else 0).natAbs < 2^w
  refine lt_of_le_of_lt ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)) gap
  · have pos : 0 < a := by unfold a; exact_mod_cast (num (Select.binary n)).1
    have lo := Int.emod_nonneg (c i) pos.ne'
    have hi := Int.emod_lt_of_pos (c i) pos
    have lim : f (Select.binary n) ≤ 2^e := (num _).2.le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
    unfold a at *
    omega
  split
  · exact part _
  simp

end ThinMatmul.Aspect.Mesh.JointTable
