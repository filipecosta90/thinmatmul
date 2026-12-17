import SeedVector
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows GroupSize
open IntegralAlgebra (K Prepared padded_group)
open SmoothOrders (Reserved lengthAt maxBits needed)
open PackedFourier (Ticket trace)
open SingleRun (Three)
open PackedBranch.Parallel (Flow)
open scoped ThinMatmul.ChainRows.MoverEq
attribute [local csimp] Runtime.updates Runtime.returned Runtime.paid Runtime.run_eq Runtime.width_eq Runtime.storage_eq
variable {μ : ℕ} {plain : Bool}
variable {n d L C Q m p : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (pick : Flow.Crop.Selector (K R.1))

open IntegralAlgebra IntegralLayers
open Initial (matrixRows MatrixSlot)
open RunLoans (final)
open StoppedList (Input)
def compose {fee : Ticket → Limit} (ok : b.Pending R pick C (n^C) Q (bitCap n C) fee)
    (h : ChainRows.Paid n d C Q (finish (bill fee b.tickets + wiring))) :
    Flat.Body b R (Flow.Crop.reader pick) C := by
  letI : DecidableEq (b.arrays R.1).X := inferInstanceAs (DecidableEq (IntegralAlgebra.Initial.MatrixSlot L n d))
  let r := b.assemble R pick ok
  let i := r.1
  let j := r.2.1
  let t := r.2.2.val
  have run := r.2.2.property
  let g := b.path.built
  let D := Prepared.startConfig L n b.roots
  let slots := Prepared.vectorSlots L n b.roots
  let nd := Prepared.vectorSlots_nd L n b.roots
  let le := g.restored b.big
  let e := Prepared.starIndex L n b.roots
  let src : Input (actualCopies L a) (final L a 1) (final L a 2) ↪ MatrixSlot L n d :=
    ⟨(Flat.Ports.inputs b).place,by rw [Flat.Ports.inputs_eq]; exact b.inputPort.injective⟩
  let x := t.x.bind le i.x j.x src (leftRequest D e)
  have hx := run.x.1.bind le i.x j.x src (leftRequest D e)
  let y := vectorRun (n:=n) (d:=d) (C:=C) (B:=bitCap n C)
    (a:=final L a 2) (b:=final L a 0) le slots nd h.wide (RootSteps.ys D)
    (RootSteps.pickY D) (b.body R (Flow.Crop.reader pick)).maps.right i.y j.y t.y run.y
  let z := vectorRun (n:=n) (d:=d) (C:=C) (B:=bitCap n C)
    (a:=final L a 1) (b:=final L a 0) le slots nd h.wide (RootSteps.zs D)
    (RootSteps.pickZ D) (b.body R (Flow.Crop.reader pick)).maps.out i.z j.z t.z run.z
  refine ⟨x.fs,x.bs,y.val,z.val,?_⟩
  obtain ⟨w,eq,bs,wt⟩ := hx.grade rfl
  obtain ⟨sy,py,dy,ey,by'⟩ := y.property
  obtain ⟨sz,pz,dz,ez,bz⟩ := z.property
  have size : slots.size = (b.formula R (Flow.Crop.reader pick)).terms :=
    (g.spare_vector_cost R b.paid b.path.matchJobs b.big (Flow.Crop.reader pick)).1
  have ex : exponent w.fs ≤ (finish (bill fee b.tickets + wiring)).power := by
    rw [eq]; exact hx.power
  refine ⟨⟨w,?_,y.val,z.val,?_,(Nat.mul_le_mul_right _ wt).trans h.grade,
    h.work (l:=y.val) (r:=z.val) (sy.trans size) (sz.trans size) py pz dy dz,?_,by',bz,?_⟩,eq.symm,bs,rfl,rfl⟩
  · intro u
    rw [eq]
    have same : src u = b.layout.place u := by
      change (Flat.Ports.inputs b).place _ = _
      rw [Flat.Ports.inputs_eq]
    rw [← same]
    exact (Ribbon.bind_run (matrixRows L n d) le run.x.2 src (leftRequest D e) u).trans
      (left_fetch R le D e _ u)
  · rw [eq]; exact hx.depth.trans h.depth
  · unfold Graded.Small
    rw [eq]; exact hx.bits
  · exact (Nat.add_le_add (Nat.add_le_add ex ey) ez).trans
      (le_trans (by rw [show 3*(finish (bill fee b.tickets + wiring)).power =
        (finish (bill fee b.tickets + wiring)).power + (finish (bill fee b.tickets + wiring)).power +
          (finish (bill fee b.tickets + wiring)).power by omega]) h.power)

end ThinMatmul.BudgetTransfer.Packed
