import SectionThreePlan
import SectionThreeTap

/-! Register implementations of the actual right and output maps in
the grouped formula. The output mask is applied before transposition. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.SectionThree.Expansion
open Polynomial Transpose SharedScan Finset ScanCircuit
open FiniteFormula (Grid grid)
noncomputable section
open scoped Classical

variable {K : Type} [Field K] {b k d R H g q : ℕ} {p : Powered K b k R H}
variable (E : Expansion p d g q)

def portCost : ℕ := SectionThree.Wire.attachCost ((b*k)^d) E.terms d (b*k) R H (p.h*d)

theorem right_network (hn : b*k ≤ R) (pos : 0 < b*k) :
    ∃ N : Network K (Grid (b^d) (k^d)) E.Wire,
      N.cost ≤ E.portCost ∧
      ∀ y t, N.eval y t = ScanCircuit.dot (grid _ _).entries E.plan.right t y := by
  let v : E.Wire → Fin (p.h*d+1) := fun t => ⟨t.2.2.val, by
    have := mem_range.mp t.2.2.property
    omega⟩
  obtain ⟨N,_,cost,ok⟩ := SectionThree.Wire.attach p.Y p.right hn le_rfl pos
    (coords d (columnIndex b k)) (fun t : E.Wire => t.1.1)
      (fun t => E.path t.1.1 t.1.2.val) v
  rw [E.count_wires,show Fintype.card (Grid (b^d) (k^d)) = (b*k)^d by
    simp [Grid,mul_pow]] at cost
  exact ⟨N,cost,fun y t => (ok _ _).trans (E.plan_right _ _).symm⟩

theorem decode_network (hn : b*k ≤ R) (pos : 0 < b*k) :
    ∃ N : Network K E.Wire (Grid (b^d) (k^d)),
      N.cost ≤ E.portCost + E.terms ∧
      ∀ y o, N.eval y o = ScanCircuit.dot E.plan.wires.entries E.plan.decode o y := by
  let v : E.Wire → Fin (p.h*d+1) := fun t => ⟨p.h*d-t.2.1.val-t.2.2.val,by omega⟩
  obtain ⟨N,eo,cost,ok⟩ := SectionThree.Wire.attach (fun i j => p.Z j i)
    (fun i j => p.out j i) hn le_rfl pos (coords d (columnIndex b k))
    (fun t : E.Wire => t.1.1) (fun t => C (E.active t)) v
  rw [E.count_wires,show Fintype.card (Grid (b^d) (k^d)) = (b*k)^d by
    simp [Grid,mul_pow]] at cost
  have basis_eq (o : Grid (b^d) (k^d)) (t : E.Wire) :
      N.eval (Transpose.basis o) t = E.outMap o t := by
    let a := pairWords (columnIndex b k) ((digits d b).symm o.1,(digits d k).symm o.2)
    have ha : coords d (columnIndex b k) a = o := by simp [a,coords_pair]
    have eq (z : Word d (b*k)) : coords d (columnIndex b k) z = o ↔ z = a :=
      ⟨fun h => (coords d (columnIndex b k)).injective (h.trans ha.symm), fun h => h ▸ ha⟩
    rw [ok,coeff_C_mul,mul_comm]
    simp [evaluate,Transpose.basis,Transpose.put,eq,mul_ite,apply_ite C]
    rfl
  obtain ⟨ev,c⟩ := N.transpose_of_rows (fun t o => E.outMap o t) basis_eq
  rw [eo] at c ev
  refine ⟨N.transpose,c.trans (Nat.add_le_add cost (le_of_eq E.plan_size)),?_⟩
  exact ev

end
end ThinMatmul.SectionThree.Expansion
