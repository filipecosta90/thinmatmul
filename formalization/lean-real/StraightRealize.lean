import StraightSource
import ThinMatmul.PackedFourierTarget

namespace ThinMatmul.Aspect.Scale
open IntegralAlgebra IntegralLayers
open IntegralList (ListForm)
open IntegralPlain (Budget Source)
open GroupedCopies (Target)
open GroupedRect.Combine (Batch Block Keys blocks blocks_nd keys keys_nd)
open FiniteFormula (Grid grid grid_nd)
open SmoothOrders (orders)
open Transpose (Network basis)
open ScanCircuit (sumOn)
open scoped Classical
noncomputable section
variable {m I x y k r n d b P : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))
open ChainRows
open Layer.Sparse (vectorCost)
open MultiTensor (Rank diag)
open OuterBlocks (simultaneous)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def arena (hm : 0 < m) (r : ℕ) : Arrays (K hm) :=
  ⟨Fin r,Fin r,Fin r,Schedule.fin r,Schedule.fin r,Schedule.fin r,
    List.nodup_finRange _,List.nodup_finRange _,List.nodup_finRange _,1,false⟩

theorem block_fit {hm : 0 < m} (j : (arena hm r).Placed (simultaneous (K hm) I x y k)) :
    I*(x*y) ≤ r ∧ I*(y*k) ≤ r ∧ I*(x*k) ≤ r := by
  have bnd {a b : ℕ} (f : Ports 1 (blocks I a b).entries (Fin r)) : I*(a*b) ≤ r := by
    have h := Ports.fit f blocks_nd (Schedule.fin r)
    change 1*(blocks I a b).size ≤ _ at h
    simpa only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,one_mul] using h
  exact ⟨bnd j.x,bnd j.y,bnd j.z⟩

theorem source_of_computes {hm : 0 < m} {C p v : ℕ} {w : Limit}
    (R : Rank (simultaneous (K hm) I x y k)) (count : R.terms = r)
    {i : (arena hm r).Placed (@diag (K hm) _ R.Wire R.eq R.wires)}
    {j : (arena hm r).Placed (simultaneous (K hm) I x y k)}
    (act : (arena hm r).Computes n d C P P b w i j R.formula)
    (work : 2*r + r*(3*(P+1)*w.steps) ≤ v) (power : 3*w.power ≤ p) :
    Nonempty (Source (budget r v b p) I x y k m) := by
  subst r
  obtain ⟨X,fx⟩ := act.x
  obtain ⟨Y,fy⟩ := act.y
  obtain ⟨Z,fz⟩ := act.z
  let ports := fun u : Fin R.terms =>
    (atPort i.x (0 : Fin 1) (R.wires.get u) (List.get_mem _ _),
     atPort i.y (0 : Fin 1) (R.wires.get u) (List.get_mem _ _),
     atPort i.z (0 : Fin 1) (R.wires.get u) (List.get_mem _ _))
  let lx := fun a => atPort j.x (0 : Fin 1) a ((blocks I x y).covers _)
  let ly := fun a => atPort j.y (0 : Fin 1) a ((blocks I y k).covers _)
  let lz := fun a => atPort j.z (0 : Fin 1) a ((blocks I x k).covers _)
  refine Layers.source (P:=P) (hm:=hm) (v:=v) {
    X := Fin R.terms, Y := Fin R.terms, Z := Fin R.terms
    sx := Schedule.fin R.terms, sy := Schedule.fin R.terms, sz := Schedule.fin R.terms
    nx := List.nodup_finRange _, ny := List.nodup_finRange _, nz := List.nodup_finRange _
    ax := X.fs, ay := Y.fs, az := Z.fs, lx := lx, ly := ly, lz := lz, ports := ports
    valid := ?_, bx := X.bits, by' := Y.bits, bz := Z.bits
    power := ?_, wx := ?_, wy := ?_, wz := ?_ }
  · intro a b c
    exact PackedFourier.contract (hom hm) R ports a b c _ _ _
      (fun w => from_basis (S:=Fin R.terms) (s:=blocks I x y) blocks_nd (0 : Fin 1) fx a _ (List.get_mem _ w))
      (fun w => from_basis (S:=Fin R.terms) (s:=blocks I y k) blocks_nd (0 : Fin 1) fy b _ (List.get_mem _ w))
      (fun w => from_basis (S:=Fin R.terms) (s:=blocks I x k) blocks_nd (0 : Fin 1) fz c _ (List.get_mem _ w))
  · unfold IntegralLayers.total
    exact (Nat.add_le_add (Nat.add_le_add X.power Y.power) Z.power).trans (by omega)
  · have fit := (block_fit j).1
    simp only [vectorCost,Schedule.size_fin]
    have cut := Nat.mul_le_mul_left R.terms (Nat.mul_le_mul_left (3*(P+1)) X.depth)
    rw [← Nat.add_assoc]; exact (Nat.add_le_add (by omega) cut).trans work
  · have fit := (block_fit j).2.1
    simp only [vectorCost,Schedule.size_fin]
    have cut := Nat.mul_le_mul_left R.terms (Nat.mul_le_mul_left (3*(P+1)) Y.depth)
    exact (Nat.add_le_add (by omega) cut).trans work
  · simp only [vectorCost,Schedule.size_fin]
    have cut := Nat.mul_le_mul_left R.terms (Nat.mul_le_mul_left (3*(P+1)) Z.depth)
    exact (Nat.add_le_add (by omega) cut).trans work

end
end ThinMatmul.Aspect.Scale
