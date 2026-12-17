import SeedBody
import LiveTables

/-! Only the executable parts of the group loaders and the single
initial root program pass to the record generator. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra IntegralAlgebra.Initial SmoothOrders SingleRun WindowPower
open IntegralLayers (raw)
open StoppedList (Input)
open RunLoans (final)
variable {μ n d L m p C : ℕ} {a : Three n d μ} {plain : Bool}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (choice : PackedBranch.Group.Reader (K R.1))

variable {b R}
def relay (pick : PackedBranch.Parallel.Flow.Crop.Selector (K R.1))
    (v : Body b R (PackedBranch.Parallel.Flow.Crop.reader pick) C) (root : Start b R C)
    (D : ℕ) (le : width n ≤ n^C) :
    View (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) m where
  hm := R.1
  J := Input (actualCopies L a) (final L a 1) (final L a 2)
  dj := inputEq _ _ _
  S := MatrixSlot L n d
  U := v.Y.S
  V := v.Z.S
  r := (Prepared.matrixWires L n b.roots).length
  P := n^C
  Q := v.Y.Q
  B := v.Z.Q
  D := D
  layout := Ports.inputs b
  rightSlots := v.Y.slots
  outputSlots := v.Z.slots
  right_nd := v.Y.nd
  output_nd := v.Z.nd
  X := v.fs ++ root.fs.map (Graded.widenStep le)
  Y := v.Y.program ++ (((Prepared.vectors R L b.roots).map
    (Graded.widenStep v.Y.le)).map (Graded.embedStep v.Y.pos))
  Z := v.Z.program ++ (((Prepared.vectors R L b.roots).map
    (Graded.widenStep v.Z.le)).map (Graded.embedStep v.Z.pos))
  key := some
  loadY := v.Y.src
  loadZ := v.Z.src
  ports := fun i =>
    let dst := Ports.vector L n b.roots i
    (Prepared.matrixPort L n b.roots i,v.Y.pos.put dst,v.Z.pos.put dst)
  bands := v.bs ++ root.bs.map (shift v.fs.length)

end ThinMatmul.BudgetTransfer.Flat
