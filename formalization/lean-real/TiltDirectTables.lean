import TiltDirectSparse

/-! Ordered scalar tapes for the actual three powered networks.
The lists contain only integer tables. In particular an array repeated
on the X side repeats the same stored tables in grid order. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Direct
open Lean.Grind Transpose GroupedRect
open BoundedBank (Allowed)
open Addressed ScanCircuit
open GroupedRect.Combine GroupedCopies IntegralList FiniteFormula
variable {K : Type} [Lean.Grind.CommRing K] {ok : K → Prop} {d x y z r e u v : ℕ}
local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block d x y))

theorem network (F : ListForm K (Target d x y z) r e) (W : ℕ)
    (build : ∀ D : Safe ok (Inputs u v d x y), (∀ i, D.Has (fun X => X i)) →
      D.Builds W (fun V => ∀ (p : Grid u v) (i : Fin e), V.Has (fun X =>
        sumOn (blocks d x y).entries (fun j => F.extra i j * X (p,j)))))
    (values : List K)
    (h : ∀ D ins, scalars (build D ins).dest.N.gates = scalars D.N.gates ++ values) :
    scalars (first_network F W build).val.gates = values := by
  let s := (grid u v).pair (blocks d x y)
  have hs : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  exact h (Safe.start ok s hs) (Safe.initial ok s hs)

end ThinMatmul.BudgetTransfer.Flat.Direct

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralAlgebra IntegralList IntegralPlain SmoothOrders Layer
open GroupedCopies WindowPower StoppedList
open GroupedRect GroupedRect.Combine
open Transpose ScanCircuit FiniteFormula
open Direct (scalars)
open PowerDigits (wire block)
variable {I x y k m n q t d C M u v : ℕ} (a : Data I x y k m)
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def firstTables (t u v : ℕ) : List (Coeff m) :=
  Direct.copies (u*v) (Direct.powered (I*(x*y)) a.s (Direct.layers (m:=m) a.first) t)

def rightTables (t : ℕ) : List (Coeff m) :=
  Direct.powered (I*(y*k)) a.r (Direct.layers (m:=m) a.right) t

def decodeTables (t : ℕ) : List (Coeff m) :=
  Direct.powered a.r (I*(x*k)) (Direct.layers (m:=m) a.output).reverse t

variable {ok : E m → Prop}
  (allowed : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
  (pad : a.layout.slots.size ≤ a.layout.orig.size*a.D)

theorem one_tables :
    scalars (a.single_left allowed pad).1.gates =
      (Direct.layers (m:=m) a.first).map (unpack (m:=m)) := by
  let L := GroupedRect.Combine.blocks I x y
  let A := Addressed.Safe.start ok L blocks_nd
  let f := Unpadded.prefixNet a.layout a.X
  let load (X : StoppedList.Input I x y → E m) (j : Fin a.j) := ((a.key j).map X).getD 0
  let seen : ∀ j, A.Has (fun X => load X j) := by
    intro j
    unfold load
    cases a.key j with
    | none => exact A.nil
    | some i => exact Addressed.Safe.initial ok L blocks_nd i
  have safe : BoundedBank.Allowed ok f.gates := Layer.Sparse.allowed ok a.layout.slots false _ allowed
  exact (Direct.single A f load seen safe).trans (Direct.sparse (m:=m) a.first)

theorem power_tables (ht : 0 < t) :
    scalars (a.power_left allowed pad t ht).1.gates =
      (Direct.powered (I*(x*y)) a.s (Direct.layers (m:=m) a.first) t).map (unpack (m:=m)) := by
  have rows := a.one_tables allowed pad
  unfold power_left
  generalize a.single_left allowed pad = raw at rows ⊢
  obtain ⟨L,cost,hl,ev⟩ := raw
  dsimp only at rows ⊢
  refine (Direct.power_all (wire a.s) (block I x y) a.leftMatrix L hl ev t).trans ?_
  rw [rows,Direct.powered_map]
  simp only [block,wire,GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size]

theorem first_tables (ht : 0 < t) (u v : ℕ) :
    scalars (a.first_raw allowed pad t ht u v).1.gates =
      (a.firstTables t u v).map (unpack (m:=m)) := by
  have rows := a.power_tables allowed pad ht
  unfold first_raw
  generalize a.power_left allowed pad t ht = raw at rows ⊢
  obtain ⟨L,cost,hl,ev⟩ := raw
  dsimp only at rows ⊢
  apply Direct.network
  intro A ins
  refine (Direct.calls A (grid u v).entries L (fun X p i => X (p,i))
    (fun p _ i => ins (p,i)) hl).trans ?_
  rw [rows,firstTables,Direct.copies_map,show (grid u v).entries.length = u*v from grid_size ..]

theorem direct_tables (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
    (room : q ≤ u*v) :
    let G := ((a.wideSourceCode hn hm pos p s h).2 u v room).1
    scalars G.first.gates = (a.firstTables t u v).map (unpack (m:=m)) ∧
    scalars G.right.gates = (a.rightTables t).map (unpack (m:=m)) ∧
    scalars G.decode.gates = (a.decodeTables t).map (unpack (m:=m)) := by
  let vec := fun z => Height (orders m) z (2^(bitCap n C))
  have hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2 := h.Y
  have hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2 := h.Z
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    a.Y a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    a.Z a.loadZ (fun w => (a.ports w).2.2)
  have vr := Direct.power_all (wire a.r) (block I y k) a.rightCode R
    (Sparse.allowed vec a.rightSlots false _ hy) (Sparse.forward _ _ _ _ _ _ _) t
  have vd := Direct.power_all (block I x k) (wire a.r) a.outputCode Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
  refine ⟨a.first_tables (ok:=vec) h.X h.pad p.positive.2.1 u v,vr.trans ?_,vd.trans ?_⟩
  · rw [show scalars R.gates = _ from Direct.sparse (m:=m) a.right,rightTables,Direct.powered_map]
    simp only [block,wire,GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size]
  · rw [Direct.adjoint,show scalars Z.gates = _ from Direct.sparse (m:=m) a.output,
      decodeTables,Direct.powered_map,List.map_reverse]
    simp only [block,wire,GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size]

end ThinMatmul.BudgetTransfer.Flat.Data
