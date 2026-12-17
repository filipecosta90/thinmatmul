import TrialNat

/-! Recover logarithms and prime-power factors by bounded loops.
Capping a power at R+1 preserves all comparisons with numbers at
most R. For a positive dividend it also preserves divisibility. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open Cascade.Compile SmoothOrders
variable {R r s t n l w k z : ℕ} {α β : Type}


def powFee (R : ℕ) := R*unitCost R+1
def logFee (R : ℕ) := R*(powFee R+unitCost R+4)
def factorFee (R : ℕ) := R*(powFee R+divCost R+2+4)+powFee R

def log (x y : ℕ) (hx : x ≤ R) (hy : y ≤ R) (large : 1 < x) :
    Run (Nat.log x y) (logFee R) := by
  let f := fun i => decide (x^i ≤ y)
  have eq : Nat.findGreatest (fun i => f i = true) R = Nat.log x y := by
    refine best f ((Nat.log_le_self x y).trans hy) ?_ ?_
    · intro h
      have ny : y ≠ 0 := by intro e; simp [e] at h
      exact decide_eq_true (Nat.pow_log_le_self _ ny)
    · intro i _ hi
      have e : x^i ≤ y := of_decide_eq_true hi
      have yn := (pow_pos (show 0 < x by omega) i).trans_le e
      exact (Nat.le_log_iff_pow_le large yn.ne').mpr e
  refine (Run.greatest R f (t:=powFee R+unitCost R) ?_).cast eq
  intro i hi
  let a := power x i hx
  refine ⟨(decide (a.out.1 ≤ y),a.out.2+unitCost R),?_,
    Nat.add_le_add_right (a.paid.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hi))) _⟩
  simp only [a.ok,f,capped]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

def modPower (q m i : ℕ) (hq : q ≤ R) (hm : m ≤ R) (hi : i ≤ R) (pm : 0 < m) :
    Run (decide (q^i ∣ m)) (powFee R+divCost R+2) := by
  let a := power q i hq
  let b := divides (min R a.out.1) m (min_le_left _ _) hm
  refine ⟨(decide (a.out.1 ≤ R) && b.out.1,a.out.2+b.out.2+2),?_,
    Nat.add_le_add_right (Nat.add_le_add
      (a.paid.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hi))) b.paid) _⟩
  simp only [b.ok,a.ok,capped]
  by_cases h : q^i ≤ R
  · simp [min_eq_right (Nat.le_succ_of_le h),h]
  have miss : ¬ q^i ∣ m := fun e => h ((Nat.le_of_dvd pm e).trans hm)
  simp [min_eq_left (show R+1 ≤ q^i by omega),miss]

def part (q m : ℕ) (hq : q ≤ R) (hm : m ≤ R) (prime : Nat.Prime q) (pm : 0 < m) :
    Run (q^(m.factorization q)) (factorFee R) := by
  let f := fun i => decide (q^i ∣ m)
  have bd : m.factorization q ≤ R :=
    (Nat.le_mul_of_pos_left _ prime.pos).trans (Nat.mul_factorization_le.trans hm)
  have eq : Nat.findGreatest (fun i => f i = true) R = m.factorization q := by
    refine best f bd (fun _ => decide_eq_true (Nat.ordProj_dvd _ _)) ?_
    exact fun i _ e => (prime.pow_dvd_iff_le_factorization pm.ne').mp (of_decide_eq_true e)
  let expn := (Run.greatest R f (t:=powFee R+divCost R+2)
    (fun i hi => modPower q m i hq hm hi pm)).cast eq
  let a := expn.next (f:=capped R q) bd (t:=powFee R)
    (fun i hi => (power q i hq).widen (Nat.succ_le_succ (Nat.mul_le_mul_right _ hi)))
  exact a.cast (min_eq_right (Nat.le_succ_of_le ((Nat.ordProj_le q pm.ne').trans hm)))

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
