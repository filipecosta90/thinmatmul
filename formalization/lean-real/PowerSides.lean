import PlainInput

/-! The two side networks depend only on the product wires. The left
dictionary can retain all slots or stop early. -/
namespace ThinMatmul.BudgetTransfer.Seed
open IntegralAlgebra IntegralLayers Layer WindowPower WeightedScan RealScores
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList Transpose
open ScanCircuit
open PowerDigits (wire block tensor)
open BoundedBank (Allowed)
noncomputable section
variable {n q d t I x y k C m W : ℕ} {padLimit : ℝ}
variable (a : Seed n d I x y k C m W padLimit)

theorem power_sides (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (vec : E m → Prop)
    (hy : ∀ f ∈ cleared a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (hz : ∀ f ∈ cleared a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2) :
    ∃ (V : Network (E m) (Input (I^t) (y^t) (k^t)) (Fin (a.r^t)))
      (Z : Network (E m) (Fin (a.r^t)) (Input (I^t) (x^t) (k^t))),
      Allowed vec V.gates ∧ Allowed vec Z.gates ∧
      (∀ Y w, V.eval Y w = sumOn (blocks (I^t) (y^t) (k^t)).entries
        (fun j => tensor (wire a.r) (block I y k) a.right t w j * Y j)) ∧
      (∀ X o, Z.eval X o = sumOn (List.finRange (a.r^t))
        (fun w => tensor (block I x k) (wire a.r) a.output t o w * X w)) ∧
      ((a.r^t:ℕ):ℝ) ≤ area (I^t) (x^t) (y^t)*factor (3*C+2:ℕ) q ∧
      (V.cost:ℝ)+Z.cost ≤ area (I^t) (x^t) (y^t)*factor (3*C+2:ℕ) q := by
  classical
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    (cleared a.Y) a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    (cleared a.Z) a.loadZ (fun w => (a.ports w).2.2)
  obtain ⟨V,vbill,cleanV,rv⟩ := PowerDigits.network_allowed (wire a.r) (block I y k) a.right R
    (Sparse.allowed vec a.rightSlots false _ hy)
    (Sparse.forward _ _ _ _ _ _ _) t
  obtain ⟨W,wbill,cleanW,rw⟩ := PowerDigits.network_allowed (block I x k) (wire a.r) a.output Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
  have rlim : R.cost ≤ I*(y*k)+Sparse.vectorCost a.rightSlots a.Q a.Y.length := by
    have b := Sparse.vector_cost (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
      (cleared a.Y) a.loadY (fun w => (a.ports w).2.1)
    simpa only [R,GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,
      cleared,List.length_map] using b
  have zlim : Z.transpose.cost ≤ a.r+Sparse.vectorCost a.outputSlots a.B a.Z.length := by
    have b := Sparse.reverse_cost (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
      (cleared a.Z) a.loadZ (fun w => (a.ports w).2.2)
    simpa only [Z,cleared,List.length_map] using b
  obtain ⟨count,work⟩ := vector_cost (a:=V.cost) (b:=W.cost) p s a.size a.work
    (by
      change _ ≤ (if t=0 then 1 else t*R.cost*(max (GroupedRect.Combine.blocks I y k).size (Schedule.fin a.r).size)^(t-1)) at vbill
      simp [GroupedRect.Combine.blocks,p.positive.2.1.ne'] at vbill ⊢
      exact vbill.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rlim)))
    (by
      change _ ≤ (if t=0 then 1 else t*Z.transpose.cost*(max (Schedule.fin a.r).size (GroupedRect.Combine.blocks I x k).size)^(t-1)) at wbill
      simp [GroupedRect.Combine.blocks,p.positive.2.1.ne'] at wbill ⊢
      exact wbill.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ zlim)))
  exact ⟨V,W,cleanV,cleanW,rv,rw,count,work⟩

end
end ThinMatmul.BudgetTransfer.Seed
