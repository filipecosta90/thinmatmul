import TrialFit

/-! The candidate sweep reconstructs all prime factors and all
individual padded lengths. The list of indices can be in any order. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open Cascade.Compile SmoothOrders
variable {R r s t n l w k z : ℕ} {α β : Type}

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {H p m : ℕ}

def partsFee (R : ℕ) :=
  listFee R+(R+1)*(factorFee R+40*unitCost R+2)+2
def lengthsFee (R : ℕ) := R*(orderFee R+fitFee R+2)
def acceptFee (R : ℕ) := divCost R+lengthsFee R+partsFee R+4*unitCost R
def candidateFee (R : ℕ) := R*(acceptFee R+4)

def parts (_big : Room n R) (hm : m ≤ R) (pm : 0 < m) :
    Run (decide (∀ q ∈ m.primeFactors, q ≤ n^26+2 ∧ q^(m.factorization q) ≤ n^4*(n^26+2)))
      (partsFee R) := by
  let a := factors m hm
  let f := fun q => decide (q ≤ n^26+2 ∧ q^(m.factorization q) ≤ n^4*(n^26+2))
  have step : ∀ i ∈ a.out.1, Run (f i) (factorFee R+40*unitCost R) := by
    intro i hi
    rw [a.ok,mem_marks] at hi
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hi
    let b := part i m ((Nat.le_of_dvd pm dvd).trans hm) hm prime pm
    exact ⟨(decide (i ≤ n^26+2 ∧ b.out.1 ≤ n^4*(n^26+2)),b.out.2+40*unitCost R),
      by simp only [f,b.ok],Nat.add_le_add_right b.paid _⟩
  let z := Run.all _ f step
  have len : a.out.1.length ≤ R+1 := by
    rw [a.ok];exact (short_marks m).trans (Nat.succ_le_succ hm)
  refine ⟨(z.out.1,a.out.2+z.out.2+2),?_,Nat.add_le_add_right
    (Nat.add_le_add a.paid (z.paid.trans (Nat.mul_le_mul_right _ len))) _⟩
  apply Bool.eq_iff_iff.mpr
  simp only [z.ok,a.ok,List.all_eq_true,mem_marks,f,decide_eq_true_eq]

structure Axis (L : ι → ℕ) (R : ℕ) where
  ls : List ι
  cover : ∀ i, i ∈ ls
  short : ls.length ≤ R
  small : ∀ i, L i ≤ R

def validLengths (big : Room n R) (v : Axis L R) (hm : m ≤ R) :
    Run (decide (∀ i, Select.fit n m (L i) (Select.order n m (L i)) = true))
      (lengthsFee R) := by
  let f := fun i => Select.fit n m (L i) (Select.order n m (L i))
  let a := Run.all v.ls f (t:=orderFee R+fitFee R) (fun i _ =>
    (order big (v.small i) hm).next (f:=Select.fit n m (L i))
      ((Nat.findGreatest_le _).trans hm) (fun _ hw => fit big (v.small i) hm hw))
  refine ⟨a.out,?_,a.paid.trans (Nat.mul_le_mul_right _ v.short)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [a.ok,List.all_eq_true,f,decide_eq_true_eq,v.cover,true_implies]

def accept (big : Room n R) (v : Axis L R) (hp : p.Prime) (small : p ≤ R) (hm : m ≤ R) :
    Run (Select.accepts L n p m) (acceptFee R) := by
  by_cases pm : 0 < m
  · let d := divides p m small hm
    let a := validLengths big v hm
    let b := parts big hm pm
    refine ⟨(!d.out.1 && a.out.1 && b.out.1,d.out.2+a.out.2+b.out.2+4*unitCost R),?_,
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add d.paid a.paid) b.paid) _⟩
    apply Bool.eq_iff_iff.mpr
    simp [d.ok,a.ok,b.ok,Select.accepts,hp.coprime_iff_not_dvd,pm,and_assoc]
  · exact ⟨(false,1),by simp [Select.accepts,pm],by unfold acceptFee unitCost;omega⟩

def commonOrder (big : Room n R) (v : Axis L R) (hp : p.Prime) (small : p ≤ R)
    (cap : bound ι n H ≤ R) :
    Run (Select.candidate L n H p) (candidateFee R) :=
  (Run.greatest (bound ι n H) (Select.accepts L n p) (t:=acceptFee R)
    (fun _ hi => accept big v hp small (hi.trans cap))).widen (Nat.mul_le_mul_right _ cap)

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
