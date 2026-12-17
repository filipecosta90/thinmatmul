import TrialNat

/-! Trial division also works for a rejected candidate. In particular
the scan needs no supplied list of factors or factoring oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open Cascade.Compile SmoothOrders
variable {R r s t n l w k z : ℕ} {α β : Type}

def primeFee (R : ℕ) := R*(divCost R+unitCost R+2)+unitCost R
def listFee (R : ℕ) := (R+1)*(primeFee R+divCost R+1+unitCost R+4)

def prime (m : ℕ) (hm : m ≤ R) :
    Run (decide (Nat.Prime m)) (primeFee R) := by
  let f := fun i => decide (i ∣ m → i = 1)
  have a : ∀ i ∈ List.range m, Run (f i) (divCost R+unitCost R) := by
    intro i hi
    let b := divides i m ((List.mem_range.mp hi).le.trans hm) hm
    exact ⟨(!b.out.1 || decide (i=1),b.out.2+unitCost R),by simp [b.ok,f],
      Nat.add_le_add_right b.paid _⟩
  let u := Run.all _ f a
  refine ⟨(decide (2 ≤ m) && u.out.1,u.out.2+unitCost R),?_,Nat.add_le_add_right
    (u.paid.trans (Nat.mul_le_mul_right _ (by rw [List.length_range];exact hm))) _⟩
  apply Bool.eq_iff_iff.mpr
  simp [u.ok,List.all_eq_true,f,Nat.prime_def_lt]
  exact fun _ => forall_congr' fun _ => forall_congr' fun _ => imp_iff_not_or.symm

def marks (m : ℕ) := (List.range (m+1)).filter fun q => decide (q ∈ m.primeFactors)

theorem mem_marks (m q : ℕ) : q ∈ marks m ↔ q ∈ m.primeFactors := by
  simp only [marks,List.mem_filter,List.mem_range,decide_eq_true_eq,and_iff_right_iff_imp]
  intro h
  obtain ⟨_,div,ne⟩ := Nat.mem_primeFactors.mp h
  exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div)

theorem card_marks (m : ℕ) : (marks m).length = m.primeFactors.card := by
  have n : (marks m).Nodup := List.Nodup.filter _ List.nodup_range
  have e : (marks m).toFinset = m.primeFactors :=
    Finset.ext (fun i => List.mem_toFinset.trans (mem_marks m i))
  rw [← List.toFinset_card_of_nodup n,e]

theorem short_marks (m : ℕ) : (marks m).length ≤ m+1 :=
  (List.length_filter_le _ _).trans (by rw [List.length_range])

def factors (m : ℕ) (hm : m ≤ R) : Run (marks m) (listFee R) := by
  apply Run.widen (t:=(List.range (m+1)).length*(primeFee R+divCost R+1+unitCost R+4))
  · apply Run.keep
    intro q hq
    have small := (Nat.le_of_lt_succ (List.mem_range.mp hq)).trans hm
    let test := (prime q small).both (divides q m small hm)
    refine ⟨(test.out.1 && decide (m ≠ 0),test.out.2+unitCost R),?_,
      Nat.add_le_add_right test.paid _⟩
    apply Bool.eq_iff_iff.mpr
    simp only [test.ok,Bool.and_eq_true,decide_eq_true_eq,Nat.mem_primeFactors,and_assoc]
  · exact Nat.mul_le_mul_right _ (by rw [List.length_range];omega)

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
