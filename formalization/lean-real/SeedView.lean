import FiniteExtract

/-! The data needed to emit the integer records. All real-valued
objects and all rank restrictions are confined to correctness proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open SmoothOrders IntegralAlgebra IntegralLayers Layer WindowPower ShortListScale
open StoppedList Transpose GroupedCopies GroupedRect.Combine
variable {n d I x y k C m : ℕ}

open WeightedScan
structure View (I x y k m : ℕ) where
  hm : 0 < m
  J : Type
  S : Type
  U : Type
  V : Type
  [dj : DecidableEq J]
  [ds : DecidableEq S]
  [du : DecidableEq U]
  [dv : DecidableEq V]
  r : ℕ
  P : ℕ
  Q : ℕ
  B : ℕ
  D : ℕ
  layout : Unpadded.Layout J S
  rightSlots : Schedule U
  outputSlots : Schedule V
  right_nd : rightSlots.entries.Nodup
  output_nd : outputSlots.entries.Nodup
  X : StepList hm S P
  Y : StepList hm U Q
  Z : StepList hm V B
  key : J → Option (Input I x y)
  loadY : Input I y k → U
  loadZ : Input I x k → V
  ports : Fin r → S × U × V
  bands : List (Band S ℚ)

attribute [instance] View.dj View.ds View.du View.dv
namespace View
variable (w : View I x y k m)
def e := enum w.layout.orig w.layout.unique
def f := enum w.layout.slots w.layout.distinct
def g := enum w.rightSlots w.right_nd
def h := enum w.outputSlots w.output_nd

open Aspect.Scale (eraseSteps charges)

def extract : Data I x y k m where
  j := w.layout.orig.size
  s := w.layout.slots.size
  u := w.rightSlots.size
  v := w.outputSlots.size
  r := w.r
  P := w.P
  Q := w.Q
  B := w.B
  D := w.D
  exponent := charges w.X + charges w.Y + charges w.Z
  place := tab (f w ∘ w.layout.place ∘ (e w).symm)
  fromSlot := tab fun i => (w.layout.atSlot ((f w).symm i)).map (e w)
  agreement := by
    intro j i
    rw [read_tab,read_tab]
    change Option.map _ _ = some i ↔ f w (w.layout.place ((e w).symm i)) = j
    rw [← Equiv.eq_symm_apply,← w.layout.exact_slot]
    cases w.layout.atSlot ((f w).symm j) <;> simp [← Equiv.eq_symm_apply]
  first := store (m:=m) (f w) (eraseSteps w.X)
  right := store (m:=m) (g w) (eraseSteps w.Y)
  output := store (m:=m) (h w) (eraseSteps w.Z)
  keys := tab (w.key ∘ (e w).symm)
  ys := record (GroupedRect.Combine.blocks I y k) (g w ∘ w.loadY)
  zs := record (GroupedRect.Combine.blocks I x k) (h w ∘ w.loadZ)
  target := tab fun i => (f w (w.ports i).1,g w (w.ports i).2.1,h w (w.ports i).2.2)
  tests := w.bands.map (capture (f w) (eraseSteps w.X).length)


def ofSeed (w : FixedSeed n d I x y k C m) : View I x y k m where
  hm := w.seed.hm
  J := w.seed.J
  S := w.seed.S
  U := w.seed.U
  V := w.seed.V
  r := w.seed.r
  P := w.seed.P
  Q := w.seed.Q
  B := w.seed.B
  D := w.seed.D
  layout := w.seed.layout
  rightSlots := w.seed.rightSlots
  outputSlots := w.seed.outputSlots
  right_nd := w.seed.right_nd
  output_nd := w.seed.output_nd
  X := w.seed.X
  Y := w.seed.Y
  Z := w.seed.Z
  key := w.seed.key
  loadY := w.seed.loadY
  loadZ := w.seed.loadZ
  ports := w.seed.ports
  bands := w.bands

theorem ofSeed_valid (w : FixedSeed n d I x y k C m) :
    (ofSeed w).extract.Valid n d C := Number.valid w

end View
end ThinMatmul.BudgetTransfer.Flat
