import TiltDirectLimit

/-! A charge for each gate occurrence. The sparse rows, their tensor
powers and the grafted copies preserve the two-to-one charge bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

open GroupedRect GroupedRect.Combine
open Transpose ScanCircuit FiniteFormula
open RawPort RawPort.Vector
open BoundedBank (Allowed)
open PowerDigits (wire block)
variable {ok : E m → Prop} {Z u v : ℕ}
set_option cleanup.letToHave false

open IntegralPlain SmoothOrders Layer

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

variable (allowed : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
  (pad : a.layout.slots.size ≤ a.layout.orig.size*a.D)

theorem single_sparse : SourceDebit.compact (a.single_left allowed pad).1 := by
  let L := blocks I x y
  let A := Addressed.Safe.start ok L blocks_nd
  let f := Unpadded.prefixNet a.layout a.X
  let load (X : StoppedList.Input I x y → E m) (j : Fin a.j) := ((a.key j).map X).getD 0
  let seen : ∀ j, A.Has (fun X => load X j) := by
    intro j
    unfold load
    cases a.key j with
    | none => exact A.nil
    | some i => exact Addressed.Safe.initial ok L blocks_nd i
  have safe : Allowed ok f.gates := Layer.Sparse.allowed ok a.layout.slots false _ allowed
  exact SourceDebit.call A f load seen safe (Nat.le_refl 0)
    (SourceDebit.prefix_compact _ _)

theorem power_sparse (ht : 0 < t) : SourceDebit.compact (a.power_left allowed pad t ht).1 := by
  have gen := a.single_sparse allowed pad
  unfold power_left
  generalize a.single_left allowed pad = raw at gen ⊢
  obtain ⟨L,cost,hl,ev⟩ := raw
  dsimp only at gen ⊢
  exact SourceDebit.powered (wire a.s) (block I x y) a.leftMatrix L hl ev t gen

theorem first_sparse (ht : 0 < t) (u v : ℕ) :
    SourceDebit.compact (a.first_raw allowed pad t ht u v).1 := by
  have gen := a.power_sparse allowed pad ht
  unfold first_raw
  generalize a.power_left allowed pad t ht = raw at gen ⊢
  obtain ⟨L,cost,hl,ev⟩ := raw
  dsimp only at gen ⊢
  apply SourceDebit.network
  intro A ins start
  exact SourceDebit.calls A (grid u v).entries L (fun X p i => X (p,i))
    (fun p _ i => ins (p,i)) hl start gen

theorem wide_compact (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
    (room : q ≤ u*v) :
    compactSource (a.wideSourceCode hn hm pos p s h) room := by
  let vec := fun z => Height (orders m) z (2^(bitCap n C))
  have hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2 := h.Y
  have hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2 := h.Z
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    a.Y a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    a.Z a.loadZ (fun w => (a.ports w).2.2)
  have vr := SourceDebit.powered (wire a.r) (block I y k) a.rightCode R
    (Sparse.allowed vec a.rightSlots false _ hy) (Sparse.forward _ _ _ _ _ _ _) t
    (SourceDebit.vector _ _ _ _ _ _ _)
  have vd := SourceDebit.powered (block I x k) (wire a.r) a.outputCode Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
    (SourceDebit.transposed (SourceDebit.vector _ _ _ _ _ _ _))
  exact ⟨a.first_sparse (ok := vec) h.X h.pad p.positive.2.1 u v,vr,vd⟩

theorem wide_streams (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
    (room : q ≤ u*v) {N D : ℕ} (fit : 2^q ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D) :
    BudgetTransfer.emittedSize (a.wideSourceCode hn hm pos p s h) room ≤
      6*N^(directDegree D C) := by
  obtain ⟨_,y,z,x⟩ := wide_source_bound I x y C hn hm p fit hu hv sizes
  refine (emittedSize_le _ room (a.wide_compact hn hm pos p s h room)).trans ?_
  omega

end ThinMatmul.BudgetTransfer.Flat.Data
