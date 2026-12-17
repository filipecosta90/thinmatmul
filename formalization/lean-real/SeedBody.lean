import SeedPorts
import SeedReaders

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

structure Body (C : ℕ) where
  fs : StepList R.1 (MatrixSlot L n d) (n^C)
  bs : List (Band (MatrixSlot L n d) ℚ)
  Y : VectorLoad R.1 _ _ (b.dataY R choice) (Prepared.cap n)
  Z : VectorLoad R.1 _ _ (b.dataZ R choice) (Prepared.cap n)
  certified : ∃ v : b.Loaders R choice C, fs = v.X.fs ∧ v.X.bs = bs.map RationalStop.real ∧
    Y = v.Y ∧ Z = v.Z

structure Start (C : ℕ) where
  fs : StepList R.1 (MatrixSlot L n d) (width n)
  bs : List (Band (MatrixSlot L n d) ℚ)
  certified : ∀ hc : 110 ≤ C, let g := b.path.built
    let x := finalSteps R L C hc g.hn g.hu
    fs = x.fs ∧ x.bs = bs.map RationalStop.real

variable {b R choice}
def Body.ofLoaders (v : b.Loaders R choice C)
    (bs : List (Band (MatrixSlot L n d) ℚ)) (ok : v.X.bs = bs.map RationalStop.real) :
    Body b R choice C :=
  ⟨v.X.fs,bs,v.Y,v.Z,v,rfl,ok,rfl,rfl⟩

@[instance_reducible] def inputEq (I : ℕ) (L : ℕ) (a : Three n d μ) :
    DecidableEq (Input I (final L a 1) (final L a 2)) :=
  cast (congrArg₂ (fun x y => DecidableEq (Input I x y)) (side_eq L a 1) (side_eq L a 2))
    (inferInstanceAs (DecidableEq (Input I (sideLength L a 1) (sideLength L a 2))))

def Body.view (v : Body b R choice C) (root : Start b R C)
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
