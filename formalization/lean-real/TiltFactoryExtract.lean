import TiltFactoryBase
import SeedView

/-! Export a seed under a general padding bound. The direct powered
map never performs stopping tests, so no masks are serialized. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

namespace ThinMatmul.BudgetTransfer.Flat.View
open SmoothOrders IntegralAlgebra IntegralLayers Layer WindowPower ShortListScale
open StoppedList Transpose GroupedCopies GroupedRect.Combine
variable {n d I x y k C m M : ℕ}

def withoutMasks (a : View I x y k m) : View I x y k m :=
  {a with bands := []}

theorem withoutMasks_tests (a : View I x y k m) :
    a.withoutMasks.extract.tests = [] := rfl

section
variable {W : ℕ} {R : ℝ} (w : Seed n d I x y k C m W R)

def direct : View I x y k m where
  hm := w.hm
  J := w.J
  S := w.S
  U := w.U
  V := w.V
  r := w.r
  P := w.P
  Q := w.Q
  B := w.B
  D := w.D
  layout := w.layout
  rightSlots := w.rightSlots
  outputSlots := w.outputSlots
  right_nd := w.right_nd
  output_nd := w.output_nd
  X := w.X
  Y := w.Y
  Z := w.Z
  key := w.key
  loadY := w.loadY
  loadZ := w.loadZ
  ports := w.ports
  bands := []

theorem direct_single (i : Input I x y) (j : Input I y k) (o : Input I x k) :
    PowerDigits.single (direct w).extract.layout (direct w).extract.X (direct w).extract.key
      (direct w).extract.slotCode (direct w).extract.rightCode (direct w).extract.outputCode i j o =
    (tower m).D.embed (((m^(direct w).extract.exponent:ℕ):ℤ)*(Target I x y k).coeff i j o) := by
  refine Eq.trans ?_ (w.single i j o)
  unfold PowerDigits.single
  apply congrArg (GradedExpansion.Plan.sumOn _)
  funext z
  simp only [Data.slotCode,Data.rightCode,Data.outputCode,Data.ports,Data.loadY,Data.loadZ,
    Data.X,Data.Y,Data.Z,extract,Number.erase_eq,read_store,read_tab,get_record,Function.comp_apply,
    direct,Seed.slot,Seed.right,Seed.output]
  congr 1
  · congr 1
    · apply execute
      intro s
      simp only [PowerDigits.start,Data.layout,Data.key,read_tab,Equiv.symm_apply_apply]
      cases w.layout.atSlot s <;> simp
    · apply execute
      intro s
      simp [Transpose.basis,Transpose.put]
  · apply execute
    intro s
    simp [Transpose.basis,Transpose.put]

theorem direct_valid (small : w.Small) (pad : R ≤ widePad n d M) :
    (direct w).extract.WideValid n d C M := by
  refine ⟨w.hm,direct_single w,?_,?_,w.growth.trans pad,w.positive,w.fan,?_,w.size,?_,?_,?_,?_,small.scale⟩
  · simpa only [Data.layout,extract,Schedule.size_fin,direct] using w.pad
  · simpa only [Data.layout,extract,Schedule.size_fin,direct] using w.fits
  · simp only [Data.X,extract,Number.erase_eq,read_store,List.length_map,cleared]; exact w.steps
  · simp only [Data.Y,Data.Z,Data.rightSlots,Data.outputSlots,extract,Number.erase_eq,read_store,
      List.length_map,cleared,Sparse.vectorCost,Schedule.size_fin]
    exact w.work
  · simp only [Data.X,extract,Number.erase_eq,read_store]
    exact heights (m:=m) (f (direct w)) _ small.X
  · simp only [Data.Y,extract,Number.erase_eq,read_store]
    exact heights (m:=m) (g (direct w)) _ small.Y
  · simp only [Data.Z,extract,Number.erase_eq,read_store]
    exact heights (m:=m) (h (direct w)) _ small.Z

end

end ThinMatmul.BudgetTransfer.Flat.View
