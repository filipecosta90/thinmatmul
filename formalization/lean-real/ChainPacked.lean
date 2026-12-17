import ChainWhole
import GroupSizeChain

/-! The register arrays and the execution of the three runs, including
the crop to the paid copy count and dot sizes. -/
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows GroupSize
open IntegralAlgebra (K Prepared padded_group)
open IntegralAlgebra.Initial (matrixRows MatrixSlot radius reserve)
open SmoothOrders (Reserved lengthAt maxBits needed)
open SingleRun.Spare (reserved start)
open PackedFourier (Ticket trace roll)
open MultiTensor (Restriction)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L C P Q B m p : ℕ} {a : SingleRun.Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (choice : PackedBranch.Group.Reader (K R.1))

def arrays (hm : 0 < m) (track : Bool := true) : Arrays (K hm) where
  X := MatrixSlot L n d
  Y := Fin (reserved n d) × Prepared.RootSlot L n b.roots
  Z := Fin (reserved n d) × Prepared.RootSlot L n b.roots
  sx := matrixRows L n d
  sy := Prepared.vectorSlots L n b.roots
  sz := Prepared.vectorSlots L n b.roots
  dx := b.layout.distinct
  dy := Prepared.vectorSlots_nd ..
  dz := Prepared.vectorSlots_nd ..
  h := reserved n d
  track := track

abbrev source := (Prepared.startConfig L n b.roots).tensor (K R.1)

theorem padded_room (D : MultiState.Config (2*d)) (reg : Regular D.factors)
    (pre : Restriction (b.source R) (D.tensor (K R.1)))
    (post : Restriction (D.tensor (K R.1)) (finalTensor (L:=L) R)) :
    (radius n+1)^(reserve n d) * (xs D).length ≤ (b.arrays R.1).sx.size ∧
    reserved n d * (ys D).length ≤ (b.arrays R.1).sy.size ∧
    reserved n d * (zs D).length ≤ (b.arrays R.1).sz.size := by
  let reader := PackedBranch.Group.direct (K R.1)
  obtain ⟨x,y,z⟩ := b.boundary R reader D reg pre post
  have e := (b.path.built.spare_vector_cost R b.paid b.path.matchJobs b.big reader).1
  exact ⟨x,y.trans_eq e.symm,z.trans_eq e.symm⟩

theorem room (track : Bool := true) : Room (b.arrays R.1 track) (2*d) (b.source R) (finalTensor (L:=L) R) := by
  intro D reg pre post
  obtain ⟨x,y,z⟩ := b.padded_room R D reg pre post
  have le : reserved n d ≤ (radius n+1)^(reserve n d) :=
    Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  exact ⟨(Nat.mul_le_mul_right _ le).trans x,y,z⟩

theorem belongs (l) (h : l ∈ trace b.tickets) : l ∈ a.lists := b.path.built.agrees ▸ h

def Ready (C P Q B : ℕ) (fee : Ticket → Limit) (track : Bool := true) : Prop :=
  Each (b.arrays R.1 track) (2*d) n d C P Q B fee (b.source R) (finalTensor (L:=L) R) b.tickets b.path.built.path
    (by have := b.path.built.hn; omega)
    (fun l h => (a.each (by have := b.path.built.hn; omega) b.path.built.hm
      b.path.built.hd b.path.built.hu (b.belongs l h)).1)
    (fun l h => padded_group R l (b.belongs l h)) choice

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem run {fee : Ticket → Limit} {track : Bool} (ok : b.Ready R choice C P Q B fee track) :
    ∃ i j, (b.arrays R.1 track).Computes n d C P Q B (bill fee b.tickets + wiring) i j
      (b.path.built.activeBody R b.paid b.path.matchJobs choice) := by
  let g := b.path.built
  let I := SingleRun.Spare.start L n d
  let V := RunLoans.initial L d
  let row := Prepared.balance b.paid b.path.matchJobs
  have copies : IntegralAlgebra.activeCopies L a ≤ SingleRun.run n I (trace b.tickets) := by
    unfold tickets
    rw [g.agrees]
    exact le_rfl
  exact whole g.path (by have := g.hn; omega)
    (fun l h => (a.each (by have := g.hn; omega) g.hm g.hd g.hu (b.belongs l h)).1)
    (fun l h => padded_group R l (b.belongs l h)) choice I V b.regular
    copies (row 1) (row 2) (row 0) g.live (b.room R track) ok

end
end ThinMatmul.BudgetTransfer.Packed
