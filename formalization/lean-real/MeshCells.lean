import MeshStations
import TowerMod

/-! A stored edge consists only of its finite address and its list of
signed coordinates. Its bit count includes the sign, magnitude and a
delimiter. Rows are charged in the same order as the sparse sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
namespace ThinMatmul.Aspect.Mesh.Trace
open Scale IntegralAlgebra IntegralLayers SmoothOrders
open BudgetTransfer.Flat
open Cascade.Compile (Poly sum_bounded)
open Layer.Sparse (vectorCost)
variable {m r P n N b : ℕ} {hm : 0 < m}

abbrev Cell (r m : ℕ) := Fin r × Vector ℤ (Fourier.rank (orders m))

def store (e : Fin r × E m) : Cell r m :=
  (e.1,Vector.ofFn fun i => (tower m).D.coord i e.2)

def fetch (c : Cell r m) : Fin r × E m := (c.1,Modular.restore m (fun i => c.2[i.val]))

theorem fetch_store (e : Fin r × E m) : fetch (store e) = e := by
  simp only [store,fetch,Vector.getElem_ofFn]
  exact Prod.ext rfl ((tower m).D.expand _)

def edgeBits (c : Cell r m) :=
  (c.1.val.log2+2) + ((List.finRange (Fourier.rank (orders m))).map fun i => (c.2[i.val]).natAbs.log2+3).sum

def cellCap (N : ℕ) := N+2 + N*(N+3)

theorem cell_le {e : Fin r × E m} (fit : r ≤ N) (sm : Fourier.rank (orders m) ≤ N)
    (size : b ≤ N) (h : Height (orders m) e.2 (2^b)) :
    edgeBits (store e) ≤ cellCap N := by
  refine Nat.add_le_add (Nat.add_le_add_right
    (Nat.log2_le_self _ |>.trans (e.1.isLt.le.trans fit)) 2) ?_
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right _ (by
    rw [List.length_finRange]; exact sm))
  intro i _
  simp only [store,Vector.getElem_ofFn]
  have y := Scales.bits_le (b:=b) e.2 h
  have a := Finset.le_sup (f:=fun i => ((tower m).D.coord i e.2).natAbs.log2)
    (Finset.mem_univ i)
  unfold Scales.bits at y
  exact Nat.add_le_add_right ((a.trans (Nat.le_of_succ_le_succ y)).trans size) 3

def row (u : Layer.Row (E m) (Fin r) P) := (u.main :: u.extra).map store

theorem read_row (u : Layer.Row (E m) (Fin r) P) :
    (row u).map fetch = u.main :: u.extra := by
  simp [row,List.map_map,Function.comp_def,fetch_store]

def one (f : Layer.Step (E m) (Fin r) P) :=
  (List.finRange r).map (fun i => row (f i))

def oneBits (a : List (List (Cell r m))) :=
  (a.map fun l => (l.map edgeBits).sum).sum

theorem one_le (f : Layer.Step (E m) (Fin r) P) (fit : r ≤ N)
    (sm : Fourier.rank (orders m) ≤ N) (size : b ≤ N) (bound : EdgeBits m b f) :
    oneBits (one f) ≤ r*((P+1)*cellCap N) := by
  unfold oneBits one
  rw [List.map_map]
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right _ List.length_finRange.le)
  intro i _
  change ((row (f i)).map edgeBits).sum ≤ _
  rw [row,List.map_map]
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right _
    (by rw [List.length_cons];exact Nat.succ_le_succ (f i).fit))
  intro e he
  exact cell_le fit sm size (bound i e he)

def written (xs : StepList hm (Fin r) P) := (cleared xs).map one

def bitCount (xs : StepList hm (Fin r) P) := ((written xs).map oneBits).sum

theorem bits_le (xs : StepList hm (Fin r) P) (fit : r ≤ N) (small : m ≤ N)
    (size : b ≤ N) (bound : ∀ f ∈ cleared xs, EdgeBits m b f)
    (cost : vectorCost (Schedule.fin r) P xs.length ≤ N) :
    bitCount xs ≤ N*cellCap N := by
  unfold bitCount written
  rw [List.map_map]
  apply le_trans (sum_bounded _ _ (K:=r*((P+1)*cellCap N))
    (fun f hf => one_le f fit ((rank_bound hm).trans small) size (bound f hf)))
  rw [cleared,List.length_map]
  rw [vectorCost,Schedule.size_fin] at cost
  refine le_trans ?_ (Nat.mul_le_mul_right _ cost)
  nlinarith [Nat.zero_le (xs.length * (r*((P+1)*cellCap N)))]

theorem cell_poly : Poly cellCap := by
  have x := Poly.linear
  exact (x.add (Poly.constant 2)).add (x.mul (x.add (Poly.constant 3)))

end ThinMatmul.Aspect.Mesh.Trace
