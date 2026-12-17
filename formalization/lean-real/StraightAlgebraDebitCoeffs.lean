import StraightAlgebraDebitPaths
import OrderTallies

/-! Bézout arithmetic on the multipliers actually stored in the selected
row. Allow repeated multiplication for exponentiation, four operations
per Euclidean descent, two per gcd coefficient update, and five per
entry for the final reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegralPlain
variable {m C t d n q N L : ℕ} {ρ : ℝ}

def multiplierBits (n C t : ℕ) := commonBits n * (bitCap n C * t)+1

def jointBits (n k : ℕ) := ((k+1)*(2*k)+1)*(choices n).card

def combineBits (n k : ℕ) := k + jointBits n k + (choices n).card + 2

def fixedOps (n : ℕ) := 2*(choices n).card^2 + 5*(choices n).card

def coefficientCap (n C N : ℕ) :=
  let k := multiplierBits n C N
  ((choices n).card*(bitCap n C*N) + 4*((choices n).card*(2*k)) + fixedOps n) *
    (combineBits n k)^2

namespace Entry
variable (D : Entry n)

def powers (t : ℕ) (j : choices n) := (D.cell j).2.exponent * t

def multipliers (t : ℕ) (j : choices n) := D.modulus j ^ D.powers t j

def operations (t : ℕ) :=
  (∑ j, D.powers t j) + 4*Select.divisions (D.multipliers t) (indices n) + fixedOps n

def coefficientFee (C t : ℕ) :=
  D.operations t * (combineBits n (multiplierBits n C t))^2

variable (h : D.Valid d C L ρ) (hn : 513 ≤ n) (p : WideList.Parameters n (Φ n) q t d)
include h hn p

theorem numbers (j : choices n) :
    0 < D.multipliers t j ∧ D.multipliers t j < 2^multiplierBits n C t := by
  have lim : ∀ i, D.modulus i ≤ 2^commonBits n := by
    obtain ⟨a,_,_,_,_,_,eq⟩ := h.origin
    rw [eq]
    exact (order_code a hn (by simp) (roots p).1 (roots p).2).2.1
  refine ⟨Nat.pow_pos (h.data j).hm,?_⟩
  have small : D.powers t j ≤ bitCap n C*t := Nat.mul_le_mul_right _ (h.data j).scale
  have eq : (2^commonBits n)^D.powers t j = 2^(commonBits n * D.powers t j) := (pow_mul ..).symm
  exact ((Nat.pow_le_pow_left (lim j) _).trans_eq eq).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ small)))

theorem coefficient_bound (fit : t ≤ N) : D.coefficientFee C t ≤ coefficientCap n C N := by
  have k : multiplierBits n C t ≤ multiplierBits n C N :=
    Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fit))
  have work := Select.joint_cost (D.multipliers t) (indices n)
    (fun j => (D.numbers h hn p j).2)
  have eq : (indices n).length = (choices n).card := by simp [indices]
  rw [eq] at work
  have cost : (∑ j, D.powers t j) ≤ (choices n).card*(bitCap n C*N) := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (D.powers t) (bitCap n C*N)
      (fun j _ => Nat.mul_le_mul (h.data j).scale fit)
  have le : combineBits n (multiplierBits n C t) ≤ combineBits n (multiplierBits n C N) := by
    unfold combineBits jointBits
    gcongr
  exact Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add cost (Nat.mul_le_mul_left _
    (work.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k))))) le_rfl)
    (Nat.pow_le_pow_left le _)

/-- Bounds also cover cancellation in every subsum of the correction,
including every multiplication and all unreduced gcd coefficients. -/
theorem coefficient_widths :
    let k := multiplierBits n C t
    let f := D.multipliers t
    let c := (Select.joint f (indices n)).2
    let a : ℤ := f (Select.binary n)
    let w := combineBits n k
    (∀ l : List (choices n), l.length ≤ (choices n).card →
      ∀ i, ((Select.joint f l).2 i).natAbs ≤ 2^(jointBits n k)) ∧
    (∀ s : Finset (choices n), (∑ j ∈ s, (f j : ℤ)*(c j/a)).natAbs < 2^w) ∧
    (∀ i, (Select.coefficients D.modulus (D.powers t) i).natAbs < 2^w) := by
  intro k f c a w
  have num : ∀ j, 0 < f j ∧ f j < 2^k := D.numbers h hn p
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

end Entry
end ThinMatmul.BudgetTransfer.Flat
