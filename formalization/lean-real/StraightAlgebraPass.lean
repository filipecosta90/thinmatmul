import StraightAlgebraEmit

/-! The fourfold instruction estimate on the exact three networks
returned by the powered catalog. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q C d t L I x y k u v e r : ℕ} {ρ : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def VisitBound {F : ListForm ℤ (Target I x y k) r e} (Q : Batch F u v) :=
    Q.first.inputs.size + Q.first.gates.length ≤ 4*Q.first.cost ∧
    Q.right.inputs.size + Q.right.gates.length ≤ 4*Q.right.cost ∧
    Q.decode.inputs.size + Q.decode.gates.length ≤ 4*Q.decode.cost

theorem gate_pass (m : choices n → ℕ)
    (sources : ∀ j, Emitted (limits n q I x y (overhead C)) I x y k (m j) q)
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (one : ∑ j, ((m j ^ (sources j).1.exponent : ℕ):ℤ)*weights m (fun j => (sources j).1) j = 1)
    (small : ∀ j, (weights m (fun i => (sources i).1) j).natAbs ≤
      2^bezoutBits n (limits n q I x y (overhead C)))
    (hn : 513 ≤ n) (hq : Φ n ≤ q) (fit : k ≤ min x y)  (room : q ≤ u*v) :
    VisitBound ((IntegerCode.assemble m sources size one small hn hq fit).batch u v room).1 := by
  let S := fun j => (sources j).1
  let N := fun j => ((sources j).2 u v room).1
  let J := fun j => (S j).piece (weights m S j)
  exact BatchBuilder.emitted J (fun j => (S j).code (weights m S j) (N j)) (indices n)
    (fun j => BatchBuilder.projected (IntegralAlgebra.tower (m j)).D (N j))

end ThinMatmul.BudgetTransfer
