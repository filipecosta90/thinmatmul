import ResidueSelectBatch

/-! Price the recovery of a prime-power label from an axis width.
A full scan with capped powers returns the same first match. Cost
includes computing the factors, enumerating all allowed exponents,
and testing every candidate, even those following the first match. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select
open BudgetTransfer.Flat.Sweep.Trial SmoothOrders Cascade.Compile
variable {M : ℕ}

theorem option_count (hm : 0 < M) : (options hm).length ≤ M*(M+1) := by
  let l := (Digits.factor M hm).out.1
  have h : l = orders M := (Digits.factor M hm).ok
  have bound : Fourier.common l ≤ M := by rw [h,common_eq hm]
  have small : ∀ q : {q // q ∈ l}, q.val.a ≤ M :=
    fun q => (Digits.exponents _).2.trans (Digits.order_bound bound q.val q.property)
  have total (xs : List {q // q ∈ l}) :
      (xs.map fun q => q.val.a+1).sum ≤ xs.length*(M+1) := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_*_)]
      exact Nat.add_le_add (Nat.succ_le_succ (small q)) ih
  have hl := (Digits.length_bound l).trans bound
  have t := total l.attach
  rw [List.length_attach] at t
  simp only [options,List.length_flatMap,List.length_map,List.length_finRange]
  exact t.trans (Nat.mul_le_mul_right _ (by omega))

def compareCharge (M : ℕ) := powFee M + unitCost M
def scanPrice (M : ℕ) :=
  Digits.factorPrice M + (M+1 + M*(M+1)) * (4*unitCost M) + M*(M+1)*(compareCharge M+4)

def test (hm : 0 < M) (w : ℕ) (_le : w ≤ M) (p : Part M) :
    Run (decide (p.size = w)) (compareCharge M) := by
  have bound := Digits.order_bound (common_eq hm).le p.q p.chosen
  have pos := (Digits.exponents p.q).1.trans bound
  have lim := p.le.trans ((Digits.exponents p.q).2.trans bound)
  have high : p.size ≤ M := Nat.le_of_dvd hm (divides hm p)
  let t := power p.q.p p.b pos
  refine ⟨(decide (t.out.1 = w),t.out.2+unitCost M),?_,
    Nat.add_le_add_right (t.paid.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ lim))) _⟩
  have eq : capped M p.q.p p.b = p.size := min_eq_right (Nat.le_succ_of_le high)
  exact congrArg (fun v => decide (v = w)) (t.ok.trans eq)

def inspect (hm : 0 < M) (w : ℕ) (le : w ≤ M) (xs : List (Part M)) :
    Run (xs.find? fun p => decide (p.size = w)) (xs.length*(compareCharge M+4)) := by
  match xs with
  | [] => exact ⟨(none,0),rfl,Nat.zero_le _⟩
  | p::xs =>
    let y := test hm w le p
    let z := inspect hm w le xs
    refine ⟨(if y.out.1 then some p else z.out.1,y.out.2+z.out.2+4),?_,?_⟩
    · simp only [List.find?_cons,y.ok,z.ok]
      cases decide (p.size = w) <;> rfl
    · have := y.paid
      have := z.paid
      dsimp only
      rw [List.length_cons,Nat.succ_mul]
      omega

/-- Every genuine axis has width at most M. The scan does not rely
on the existence or uniqueness of a matching candidate. -/
def scan (hm : 0 < M) (w : ℕ) (_le : w ≤ M) : Run (choose hm w) (scanPrice M) := by
  let b := inspect hm w _le (options hm)
  let init := Digits.factorPrice M + (M+1 + M*(M+1)) * (4*unitCost M)
  exact ⟨(b.out.1,init+b.out.2),b.ok,Nat.add_le_add_left
    (b.paid.trans (Nat.mul_le_mul_right _ (option_count hm))) _⟩

theorem scanPrice_poly : Poly scanPrice := by
  have c := Poly.constant
  have m := Poly.linear
  have b := m.add (c 2)
  have unit := (c 32).mul (((b.mul b).add m).add (c 2))
  have len := m.mul (m.add (c 1))
  have pow := (m.mul unit).add (c 1)
  exact ((Digits.factorPrice_poly m).add (((m.add (c 1)).add len).mul ((c 4).mul unit))).add
    (len.mul ((pow.add unit).add (c 4)))

theorem scan_exact (hm : 0 < M) (p : Part M) (large : 1 < p.size) :
    let a := scan hm p.size (Nat.le_of_dvd hm (divides hm p))
    a.out.1 = some p ∧ a.out.2 ≤ scanPrice M :=
  ⟨(scan hm p.size _).ok.trans (chosen hm p large),(scan hm p.size _).paid⟩

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select
