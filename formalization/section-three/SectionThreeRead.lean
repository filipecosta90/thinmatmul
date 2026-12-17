import SectionThreePlan

/-! Read every extra key of the grouped formula with two families of
shared scans. A family uses one packet code across all factor tests. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.SectionThree
open Polynomial Finset SharedScan ScanCircuit PacketRecovery CyclicScans
open FiniteFormula (Grid grid)
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {b k d R H g q B : ℕ} {p : Powered K b k R H}
    {W L η c γ : ℝ}

namespace Expansion
variable (E : Expansion p d g q)

theorem plan_extra (i : Fin (extras R (b^2) d g q H)) (x : Grid (b^d) (b^d) → K) :
    let v := (slot R (b^2) d g q H).symm i
    let e := v.1.val
    ScanCircuit.dot (grid _ _).entries E.plan.first (.inr i) x =
      (evaluate (E.bank.matrix g e.1 e.2.1 e.2.2.1) e.2.2.2
        (fun z => C (x (coords d (squareIndex b) z)))).coeff v.2.val := by
  intro v e
  change sumOn (grid _ _).entries
    (fun j => scalarRow (squareIndex b) (E.savedRow e) v.2.val j * x j) = _
  rw [read_row]
  rfl
end Expansion
end
end ThinMatmul.SectionThree
