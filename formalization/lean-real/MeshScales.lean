import MeshMeter
import StraightSourceDebitScales
import TowerSetup

/-! Count the coefficient matrices that are actually produced,
including all columns, cleared scales, transposed additions and
the common tower table. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
namespace ThinMatmul.Aspect.Mesh
open Scale IntegralAlgebra IntegralPlain Transpose SmoothOrders
open SourceDebit (compact)
open BudgetTransfer.Flat
open CoordinateBatchHeight (Small)
open Layer.Sparse (vectorCost)
open Cascade.Compile (Poly)
variable {m I x y k r P b v p n N : ℕ} {hm : 0 < m}
namespace Trace
variable (D : Layers hm I x y k r P b v p)

theorem sparse :
    compact D.supplied.2.1.first ∧ compact D.supplied.2.1.right ∧
    compact D.supplied.2.1.decode := by
  open GroupedRect GroupedRect.Combine FiniteFormula in
  let sched := (grid 1 1).pair (blocks I x y)
  have nd : sched.entries.Nodup := Dense.distinct_pair _ _
    FiniteFormula.grid_nd GroupedRect.Combine.blocks_nd
  let A := (GroupedRect.Bank.start (E m) sched nd).N
  have start : compact A := by change (0:ℕ) ≤ _;exact Nat.zero_le _
  let f := fun j : GroupedRect.Combine.Block I x y =>
    Sum.inl (β:=Unit) (((0,0) : Fin 1 × Fin 1),j)
  have vec := SourceDebit.vector (GroupedRect.Combine.blocks I x y) GroupedRect.Combine.blocks_nd
    D.sx D.nx (eraseSteps D.ax) D.lx (fun w => (D.ports w).1)
  refine ⟨SourceDebit.graft start vec f,?_,?_⟩
  · exact SourceDebit.vector (GroupedRect.Combine.blocks I y k) GroupedRect.Combine.blocks_nd
      D.sy D.ny (eraseSteps D.ay) D.ly (fun w => (D.ports w).2.1)
  exact SourceDebit.transposed (SourceDebit.vector (GroupedRect.Combine.blocks I x k)
    GroupedRect.Combine.blocks_nd D.sz D.nz (eraseSteps D.az) D.lz (fun w => (D.ports w).2.2))

def sheetCost {X Y : Type} (n : ℕ) (T : Network (E m) X Y) :=
  T.inputs.size + T.gates.length + Scales.charges n T.gates

def sheetCap (N : ℕ) := 2*N + 2*N*Scales.fee N N

theorem sheet_bound {X Y : Type} (T : Network (E m) X Y) (tiny : compact T)
    (size : T.cost ≤ N) (coeff : Small (tower m).D T.gates b)
    (hm' : 0 < m) (modulus : m ≤ N) (bits : commonBits n ≤ N) (height : b ≤ N) :
    sheetCost n T ≤ sheetCap N := by
  have h := tiny.bound.trans (Nat.mul_le_mul_left 2 size)
  exact Nat.add_le_add h ((BudgetTransfer.Flat.Scales.charges_le _ coeff
    ((rank_bound hm').trans modulus) bits height).trans
    (Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans h)))

def source (n : ℕ) :=
  let A := D.supplied.2.1
  sheetCost n A.first + sheetCost n A.right + sheetCost n A.decode +
    (Digits.setup m hm).out.2

theorem source_bound (small : v ≤ N) (modulus : m ≤ N) (bits : commonBits n ≤ N)
    (height : b ≤ N) :
    source D n ≤ sheetCap N + sheetCap N + sheetCap N + Digits.setupPrice m := by
  obtain ⟨l,r,o⟩ := sparse D
  obtain ⟨f,h,g⟩ := D.supplied.2.property.1
  obtain ⟨a,d,e⟩ := D.supplied.2.property.2
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (sheet_bound _ l (a.trans small) f hm modulus bits height)
    (sheet_bound _ r (d.trans small) h hm modulus bits height))
    (sheet_bound _ o (e.trans small) g hm modulus bits height)) (Digits.setup m hm).paid

theorem cap_poly : Poly sheetCap := by
  have h := Poly.linear
  have v := (Poly.constant 2).mul h
  have p₁ := Poly.constant 1
  have p : Poly (fun x => Scales.fee x x) :=
    (h.mul (h.mul v)).mul ((((h.add p₁).add h).add p₁).power 2)
  exact v.add (v.mul p)

end Trace
end ThinMatmul.Aspect.Mesh
