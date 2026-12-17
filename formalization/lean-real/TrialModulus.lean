import TrialAccept

/-! Avoid building a chain of large intermediate products. Search
down from the cap and keep the last positive common multiple.
The already proved bound on the desired modulus ensures a hit. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open Cascade.Compile SmoothOrders
variable {R r s t n l w k z : ℕ} {α β : Type}

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {H p m : ℕ}

def dividesAllFee (R : ℕ) := R*(orderFee R+divCost R+2)+2*unitCost R
def modulusFee (R : ℕ) := candidateFee R+R*(dividesAllFee R+4)+unitCost R

def every (big : Room n R) (v : Axis L R) (hm : m ≤ R) (_hz : z ≤ R) :
    Run (decide (0 < R-z ∧ ∀ i, Select.order n m (L i) ∣ R-z)) (dividesAllFee R) := by
  let f := fun i => decide (Select.order n m (L i) ∣ R-z)
  let a := Run.all v.ls f (t:=orderFee R+divCost R) (fun i _ =>
    (order big (v.small i) hm).next (f:=fun j => decide (j ∣ R-z))
      ((Nat.findGreatest_le _).trans hm) (fun _ hw => divides _ _ hw (by omega)))
  refine ⟨(decide (z < R) && a.out.1,a.out.2+2*unitCost R),?_,
    Nat.add_le_add_right (a.paid.trans (Nat.mul_le_mul_right _ v.short)) _⟩
  apply Bool.eq_iff_iff.mpr
  simp only [a.ok,List.all_eq_true,f,decide_eq_true_eq,v.cover,true_implies,
    Bool.and_eq_true,tsub_pos_iff_lt]

theorem reversed (a : ι → ℕ) (high : Finset.univ.lcm a ≤ R)
    (pos : 0 < Finset.univ.lcm a) :
    Nat.findGreatest (fun z => decide (0 < R-z ∧ ∀ i, a i ∣ R-z) = true) R =
      R-Finset.univ.lcm a := by
  refine best _ (Nat.sub_le ..) ?_ ?_
  · intro _
    apply decide_eq_true
    rw [Nat.sub_sub_self high]
    exact ⟨pos,fun i => Finset.dvd_lcm (Finset.mem_univ i)⟩
  · intro i hi ok
    obtain ⟨p,dvd⟩ := of_decide_eq_true ok
    have h : Finset.univ.lcm a ≤ R-i :=
      Nat.le_of_dvd p (Finset.lcm_dvd (fun j _ => dvd j))
    omega

def modulus (big : Room n R) (v : Axis L R) (hp : p.Prime) (small : p ≤ R)
    (cap : bound ι n H ≤ R) (high : Select.modulus L n H p ≤ R)
    (pos : 0 < Select.modulus L n H p) :
    Run (Select.modulus L n H p) (modulusFee R) := by
  let a := commonOrder big v hp small cap
  have hm : a.out.1 ≤ R := by rw [a.ok];exact (Nat.findGreatest_le _).trans cap
  let f := fun z => decide (0 < R-z ∧ ∀ i, Select.order n a.out.1 (L i) ∣ R-z)
  let b := Run.greatest R f (t:=dividesAllFee R) (fun i hi => every big v hm hi)
  refine ⟨(R-b.out.1,a.out.2+b.out.2+unitCost R),?_,
    Nat.add_le_add_right (Nat.add_le_add a.paid b.paid) _⟩
  dsimp only
  rw [b.ok]
  let answer (x : ℕ) := Nat.findGreatest (fun i =>
    decide (0 < R-i ∧ ∀ z, Select.order n x (L z) ∣ R-i) = true) R
  change R-answer a.out.1 = _
  rw [a.ok]
  exact (congrArg (R-·) (reversed (Select.lengths L n H p) high pos)).trans
    (Nat.sub_sub_self high)

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
