import TrialPrime
import TrialPower

/-! A divisor is a legal padding length only if it lies in the
reservation interval and has sufficiently few distinct primes. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open Cascade.Compile SmoothOrders
variable {R r s t n l w k z : ℕ} {α β : Type}


structure Room (n R : ℕ) : Prop where
  big : 1 < n
  nsmall : n ≤ R
  square : n^2 ≤ R
  twenty : n^20 ≤ R
  cutoff : n^26+2 ≤ R
  power : n^4*(n^26+2) ≤ R

def quotaFee (R : ℕ) := R*(unitCost R+4)+32*unitCost R
def digitsFee (R : ℕ) := logFee R+logFee R+32*unitCost R
def fitFee (R : ℕ) := quotaFee R+digitsFee R+divCost R+listFee R+8*unitCost R
def orderFee (R : ℕ) := R*(fitFee R+4)

def quota (big : Room n R) (hl : l ≤ R) : Run (reservation n l) (quotaFee R) := by
  let f := fun i => decide (i*n^20 ≤ l)
  have pos : 0 < n^20 := pow_pos (lt_trans Nat.one_pos big.big) _
  have answer : Nat.findGreatest (fun i => f i = true) R = l/n^20 := by
    refine best f ((Nat.div_le_self _ _).trans hl)
      (fun _ => decide_eq_true (Nat.div_mul_le_self l _)) ?_
    exact fun i _ h => (Nat.le_div_iff_mul_le pos).mpr (of_decide_eq_true h)
  let a := Run.greatest R f (t:=unitCost R) (fun i hi =>
    ⟨(decide ((product i (n^20)).length ≤ l),unitCost R),
      by simp only [product_size,f],le_rfl⟩)
  exact ⟨(l+a.out.1,a.out.2+32*unitCost R),by simp only [a.ok,answer,reservation],
    Nat.add_le_add_right a.paid _⟩

def digits (big : Room n R) (hl : l ≤ R) : Run (digitBound n l) (digitsFee R) := by
  let a := log (n^2) l big.square hl (one_lt_pow₀ big.big (by decide))
  let b := log 2 (n^26+2) ((show 2 ≤ n from big.big).trans big.nsmall) big.cutoff (by decide)
  exact ⟨(a.out.1+b.out.1,a.out.2+b.out.2+32*unitCost R),by simp only [a.ok,b.ok,digitBound],
    Nat.add_le_add_right (Nat.add_le_add a.paid b.paid) _⟩

def fit (big : Room n R) (hl : l ≤ R) {m : ℕ} (hm : m ≤ R) (hw : w ≤ R) :
    Run (Select.fit n m l w) (fitFee R) := by
  let hi := quota big hl
  let d := digits big hl
  let ok := divides w m hw hm
  let a := factors w hw
  refine ⟨(decide (l ≤ w) && decide (w ≤ hi.out.1) && ok.out.1 && decide (a.out.1.length ≤ d.out.1),
    hi.out.2+d.out.2+ok.out.2+a.out.2+8*unitCost R),?_,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi.paid d.paid)
      ok.paid) a.paid) _⟩
  apply Bool.eq_iff_iff.mpr
  simp only [hi.ok,d.ok,ok.ok,a.ok,card_marks,Select.fit,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

def order (big : Room n R) (hl : l ≤ R) {m : ℕ} (hm : m ≤ R) :
    Run (Select.order n m l) (orderFee R) :=
  (Run.greatest m (Select.fit n m l) (t:=fitFee R)
    (fun _ hi => fit big hl hm (hi.trans hm))).widen (Nat.mul_le_mul_right _ hm)

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
