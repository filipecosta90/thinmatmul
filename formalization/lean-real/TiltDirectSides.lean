import TiltDirectList

/-! Retain the two executable sparse powered networks. They depend only
on product wires and vector ports. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

open Layer GroupedRect.Combine Transpose ScanCircuit
open BoundedBank (Allowed)

def power_sides (h : a.WideValid n d C M) (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (vec : E m → Prop)
    (hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2) :
    Σ V : Network (E m) (Input (I^t) (y^t) (k^t)) (Fin (a.r^t)),
      {Z : Network (E m) (Fin (a.r^t)) (Input (I^t) (x^t) (k^t)) //
      Allowed vec V.gates ∧ Allowed vec Z.gates ∧
      (∀ Y w, V.eval Y w = sumOn (blocks (I^t) (y^t) (k^t)).entries
        (fun j => tensor (wire a.r) (block I y k) a.rightCode t w j * Y j)) ∧
      (∀ X o, Z.eval X o = sumOn (List.finRange (a.r^t))
        (fun w => tensor (block I x k) (wire a.r) a.outputCode t o w * X w)) ∧
      ((a.r^t:ℕ):ℝ) ≤ area (I^t) (x^t) (y^t)*factor (3*C+2:ℕ) q ∧
      (V.cost:ℝ)+Z.cost ≤ area (I^t) (x^t) (y^t)*factor (3*C+2:ℕ) q} := by
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    a.Y a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    a.Z a.loadZ (fun w => (a.ports w).2.2)
  obtain ⟨V,vbill,cleanV,rv⟩ := PowerDigits.Compute.network_allowed (wire a.r) (block I y k) a.rightCode R
    (Sparse.allowed vec a.rightSlots false _ hy)
    (Sparse.forward _ _ _ _ _ _ _) t
  obtain ⟨W,wbill,cleanW,rw⟩ := PowerDigits.Compute.network_allowed (block I x k) (wire a.r) a.outputCode Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
  have rlim : R.cost ≤ I*(y*k)+Sparse.vectorCost a.rightSlots a.Q a.Y.length := by
    have b := Sparse.vector_cost (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
      a.Y a.loadY (fun w => (a.ports w).2.1)
    simpa only [R,GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size] using b
  have zlim : Z.transpose.cost ≤ a.r+Sparse.vectorCost a.outputSlots a.B a.Z.length := by
    have b := Sparse.reverse_cost (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
      a.Z a.loadZ (fun w => (a.ports w).2.2)
    exact b
  obtain ⟨count,work⟩ := vector_cost (a:=V.cost) (b:=W.cost) p s h.size h.work
    (by
      change _ ≤ (if t=0 then 1 else t*R.cost*(max (GroupedRect.Combine.blocks I y k).size (Schedule.fin a.r).size)^(t-1)) at vbill
      simp [GroupedRect.Combine.blocks,p.positive.2.1.ne'] at vbill ⊢
      exact vbill.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rlim)))
    (by
      change _ ≤ (if t=0 then 1 else t*Z.transpose.cost*(max (Schedule.fin a.r).size (GroupedRect.Combine.blocks I x k).size)^(t-1)) at wbill
      simp [GroupedRect.Combine.blocks,p.positive.2.1.ne'] at wbill ⊢
      exact wbill.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ zlim)))
  exact ⟨V,W,cleanV,cleanW,rv,rw,count,work⟩

end ThinMatmul.BudgetTransfer.Flat.Data
