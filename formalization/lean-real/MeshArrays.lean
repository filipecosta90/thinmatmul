import MeshCells

/-! The concrete engine uses the same finite address range on
all three legs. We store its three input address lists, all port
triples, and all edges. No comparison of functions is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace
open Scale SmoothOrders IntegralAlgebra IntegralPlain ShortListScale
open GroupedRect.Combine (blocks)
open Cascade.Compile (Poly sum_bounded)
variable {A n d C : ℕ} {z : Size} {m r N : ℕ}

structure Table (r m : ℕ) where
  writes : List (Fin r)
  X : List (List (List (Cell r m)))
  Y : List (List (List (Cell r m)))
  Z : List (List (List (Cell r m)))

def writeBits (w : List (Fin r)) := (w.map fun i => i.val.log2+2).sum

def Table.size (b : Table r m) :=
  writeBits b.writes + (b.X.map oneBits).sum + (b.Y.map oneBits).sum + (b.Z.map oneBits).sum

theorem writeBits_le (w : List (Fin r)) (hr : r ≤ N) (hw : w.length ≤ 6*N) :
    writeBits w ≤ 6*N*(N+2) := by
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right _ hw)
  intro i _
  exact Nat.add_le_add_right ((Nat.log2_le_self _).trans (i.isLt.le.trans hr)) _

variable (u : Itinerary z C A n d) (hn : 513 ≤ n) (hd : Φ n ≤ d)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def assignments {I x y k : ℕ}
    (X : GroupedRect.Combine.Block I x y → Fin r)
    (Y : GroupedRect.Combine.Block I y k → Fin r)
    (Z : GroupedRect.Combine.Block I x k → Fin r)
    (ports : Fin r → Fin r × Fin r × Fin r) :=
  (blocks _ _ _).entries.map X ++ (blocks _ _ _).entries.map Y ++
    (blocks _ _ _).entries.map Z ++
    ((List.finRange _).map fun j => (ports j).1) ++
    ((List.finRange _).map fun j => (ports j).2.1) ++
    ((List.finRange _).map fun j => (ports j).2.2)

def inputs (i : choices n) : List (Fin (resources C n d)) :=
  let L := Engine.scripts u hn hd i
  assignments L.lx L.ly L.lz L.ports

def plate (i : choices n) :
    Table (resources C n d) (Engine.moduli n (Loan.trace u.ts) i) :=
  let L := Engine.scripts u hn hd i
  ⟨inputs u hn hd i,written L.ax,written L.ay,written L.az⟩

theorem length_blocks (i j k : ℕ) : (blocks i j k).entries.length = i*(j*k) := by
  change (blocks i j k).size = _
  simp only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size]

theorem assigned {I x y k : ℕ}
    (X : GroupedRect.Combine.Block I x y → Fin r)
    (Y : GroupedRect.Combine.Block I y k → Fin r)
    (Z : GroupedRect.Combine.Block I x k → Fin r)
    (ports : Fin r → Fin r × Fin r × Fin r)
    (xy : I*(x*y) ≤ r) (yk : I*(y*k) ≤ r) (xk : I*(x*k) ≤ r) (h : r ≤ N) :
    (assignments X Y Z ports).length ≤ 6*N := by
  simp only [assignments,List.length_append,List.length_map,length_blocks,List.length_finRange]
  omega

theorem inputs_le (i : choices n) : (inputs u hn hd i).length ≤ 6*fuel C n d := by
  obtain ⟨xy,yk,xk⟩ := Engine.sizes u hn hd
  let L := Engine.scripts u hn hd i
  exact assigned L.lx L.ly L.lz L.ports xy yk xk (room u hn hd).size

def pageCap (N : ℕ) := 6*N*(N+2) + N*cellCap N + N*cellCap N + N*cellCap N

theorem page_poly : Poly pageCap := by
  have x := Poly.linear
  have h := x.mul cell_poly
  exact (((((Poly.constant 6).mul x).mul (x.add (Poly.constant 2))).add h).add h).add h

theorem plate_le (i : choices n) : (plate u hn hd i).size ≤ pageCap (fuel C n d) := by
  let p := room u hn hd
  let L := Engine.scripts u hn hd i
  have small := (p.selected u i).2
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (writeBits_le _ p.size (inputs_le u hn hd i)) ?_) ?_) ?_
  · exact bits_le L.ax p.size small p.q_le L.bx
      ((Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans (L.wx.trans p.v_le)))
  · exact bits_le L.ay p.size small p.q_le L.by'
      ((Nat.le_add_left ..).trans (L.wy.trans p.v_le))
  exact bits_le L.az p.size small p.q_le L.bz
    ((Nat.le_add_left ..).trans (L.wz.trans p.v_le))

def pageBits := ((indices n).map fun i => (plate u hn hd i).size).sum

theorem pageBits_le :
    pageBits u hn hd ≤ fuel C n d * pageCap (fuel C n d) :=
  (sum_bounded (indices n) _ (fun i _ => plate_le u hn hd i)).trans
    (Nat.mul_le_mul_right _ (count (room u hn hd)))

end ThinMatmul.Aspect.Mesh.Trace
