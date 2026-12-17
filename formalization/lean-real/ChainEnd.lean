import ChainCost
import ChainPacked

/-! Restore spare copies and load the three physical root transforms. -/
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra IntegralLayers
open Initial (MatrixSlot matrixRows)
open SmoothOrders (Reserved lengthAt maxBits needed)
open SingleRun.Spare (reserved)
open PackedFourier (Ticket)
open RunLoans (final)
open StoppedList (Input)
open WindowPower (budget)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L C Q B m p : ℕ} {a : SingleRun.Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (choice : PackedBranch.Group.Reader (K R.1))

def inputPort : Input (actualCopies L a) (final L a 1) (final L a 2) ↪ MatrixSlot L n d :=
  ⟨b.layout.place,fun i j h => Option.some.inj
    (((b.layout.exact_slot _ i).mpr h).symm.trans ((b.layout.exact_slot _ j).mpr rfl))⟩

abbrev body := b.path.built.activeBody R b.paid b.path.matchJobs choice

set_option maxHeartbeats 700000 in
theorem left {t : Limit} {i : (b.arrays R.1).Placed (b.source R)}
    {j : (b.arrays R.1).Placed (finalTensor (L:=L) R)}
    (ok : Realizes n d C (n^C) B (matrixRows L n d) true t i.x j.x (b.body R choice).maps.left) :
    ∃ x : Graded R.1 n d C (n^C) (matrixRows L n d),
      (∀ z, Layer.run (raw x.fs) (MultiTensor.delta (b.layout.place z)) = b.dataX R choice z) ∧
      x.fs.length ≤ (finish t).steps ∧ budget x.bs ≤ (finish t).grade ∧
      x.Small B ∧ exponent x.fs ≤ (finish t).power := by
  let g := b.path.built
  let D := Prepared.startConfig L n b.roots
  let e := Prepared.starIndex L n b.roots
  let f := (b.body R choice).maps.left
  let h := g.restored b.big
  obtain ⟨l,hl⟩ := Realizes.book (xs:=Initial.xs D) (a:=final L a 1) (b:=final L a 2)
    (f:=f) h ok b.inputPort (leftRequest D e)
  obtain ⟨x,hx,low⟩ := l.grade rfl
  refine ⟨x,?_,hx ▸ l.depth,low,?_,?_⟩
  · intro z
    rw [hx]
    exact (hl z).trans (left_fetch R h D e f z)
  · unfold Graded.Small
    rw [hx]
    exact l.bits
  · rw [hx]
    exact l.power

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1100000 in
theorem load {t : Limit} {i : (b.arrays R.1).Placed (b.source R)}
    {j : (b.arrays R.1).Placed (finalTensor (L:=L) R)}
    (ok : (b.arrays R.1).Computes n d C (n^C) Q (bitCap n C) t i j (b.body R choice))
    (h : Paid n d C Q (finish t)) : Nonempty (Loaders b R choice C) := by
  let D := Prepared.startConfig L n b.roots
  let slots := Prepared.vectorSlots L n b.roots
  let nd := Prepared.vectorSlots_nd L n b.roots
  let g := b.path.built
  let f := b.body R choice
  let le := g.restored b.big
  obtain ⟨x,hx,dx,wt,bx,ex⟩ := b.left R choice (i:=i) (j:=j) ok.x
  obtain ⟨y,sy,py,dy,ey,by'⟩ := ChainRows.vector (n:=n) (d:=d) (C:=C) (B:=bitCap n C)
    (a:=final L a 2) (b:=final L a 0) le slots nd h.wide (RootSteps.ys D)
    (RootSteps.pickY D) f.maps.right i.y j.y ok.y
  obtain ⟨z,sz,pz,dz,ez,bz⟩ := ChainRows.vector (n:=n) (d:=d) (C:=C) (B:=bitCap n C)
    (a:=final L a 1) (b:=final L a 0) le slots nd h.wide (RootSteps.zs D)
    (RootSteps.pickZ D) f.maps.out i.z j.z ok.z
  have size : slots.size = (b.formula R choice).terms :=
    (g.spare_vector_cost R b.paid b.path.matchJobs b.big choice).1
  refine ⟨⟨x,hx,y,z,dx.trans h.depth,(Nat.mul_le_mul_right _ wt).trans h.grade,
    h.work (l:=y) (r:=z) (sy.trans size) (sz.trans size) py pz dy dz,bx,by',bz,?_⟩⟩
  exact (Nat.add_le_add (Nat.add_le_add ex ey) ez).trans
    (le_trans (by rw [show 3*(finish t).power =
      (finish t).power + (finish t).power + (finish t).power by omega]) h.power)

theorem loaders {fee : Ticket → Limit} (ok : b.Ready R choice C (n^C) Q (bitCap n C) fee)
    (h : Paid n d C Q (finish (bill fee b.tickets + wiring))) : Nonempty (Loaders b R choice C) := by
  obtain ⟨i,j,run⟩ := b.run R choice ok
  exact b.load R choice (i:=i) (j:=j) run h

end
end ThinMatmul.BudgetTransfer.Packed
