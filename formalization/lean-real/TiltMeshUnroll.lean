import TiltMeshLayers
import SeedWalk
import SeedCarry

/-! Connect the terminal array placements to integral coefficient-list layers. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Scale
open SmoothOrders SingleRun IntegralPlain IntegralList GroupedCopies ShortListScale
open Population (ell ell_lower ell_pos)
open GroupedRect.Combine (Batch)
namespace Engine
variable {n I x y k C d : ℕ} {gs : Lists}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

open IntegralAlgebra IntegralLayers ChainRows
open GroupedRect.Combine (Block Keys blocks blocks_nd keys keys_nd)
open MultiTensor (Rank diag)
open OuterBlocks (simultaneous)
open Layer.Sparse (vectorCost)
variable {m r b P : ℕ}
@[macro_inline] def unroll {hm : 0 < m} {C p v : ℕ} {w : Limit}
    (R : Rank (simultaneous (K hm) I x y k)) (count : R.terms = r) (lines : List R.Wire) (eq : lines = R.wires)
    {i : (arena hm r).Placed (@diag (K hm) _ R.Wire R.eq R.wires)}
    {j : (arena hm r).Placed (simultaneous (K hm) I x y k)}
    (prog : Arrays.Triple (arena hm r) P P) (act : Arrays.Runs prog n d C b w i j R.formula)
    (work : 2*r + r*(3*(P+1)*w.steps) ≤ v) (power : 3*w.power ≤ p) :
    Layers hm I x y k r P b v p := by
  obtain ⟨X,fx⟩ := act.x
  obtain ⟨Y,fy⟩ := act.y
  obtain ⟨Z,fz⟩ := act.z
  have length : lines.length = r := (congrArg List.length eq).trans count
  let ports := fun u : Fin r =>
    let w := lines.get (Fin.cast length.symm u)
    have mem : w ∈ R.wires := eq ▸ List.get_mem lines _
    (atPort i.x (0 : Fin 1) w mem,
     atPort i.y (0 : Fin 1) w mem,
     atPort i.z (0 : Fin 1) w mem)
  let lx := fun a => atPort j.x (0 : Fin 1) a ((blocks I x y).covers _)
  let ly := fun a => atPort j.y (0 : Fin 1) a ((blocks I y k).covers _)
  let lz := fun a => atPort j.z (0 : Fin 1) a ((blocks I x k).covers _)
  refine {
    X := Fin r, Y := Fin r, Z := Fin r
    sx := Schedule.fin r, sy := Schedule.fin r, sz := Schedule.fin r
    nx := List.nodup_finRange _, ny := List.nodup_finRange _, nz := List.nodup_finRange _
    ax := prog.x.fs, ay := prog.y.fs, az := prog.z.fs, lx := lx, ly := ly, lz := lz, ports := ports
    valid := ?_, bx := X.bits, by' := Y.bits, bz := Z.bits
    power := ?_, wx := ?_, wy := ?_, wz := ?_ }
  · subst lines
    subst r
    intro a b c
    exact PackedFourier.contract (hom hm) R ports a b c _ _ _
      (fun w => from_basis (S:=Fin R.terms) (s:=blocks I x y) blocks_nd (0 : Fin 1) fx a _ (List.get_mem _ w))
      (fun w => from_basis (S:=Fin R.terms) (s:=blocks I y k) blocks_nd (0 : Fin 1) fy b _ (List.get_mem _ w))
      (fun w => from_basis (S:=Fin R.terms) (s:=blocks I x k) blocks_nd (0 : Fin 1) fz c _ (List.get_mem _ w))
  · unfold IntegralLayers.total
    exact (Nat.add_le_add (Nat.add_le_add X.power Y.power) Z.power).trans (by omega)
  · have fit := (block_fit j).1
    simp only [vectorCost,Schedule.size_fin]
    have cut := Nat.mul_le_mul_left r (Nat.mul_le_mul_left (3*(P+1)) X.depth)
    rw [← Nat.add_assoc]; exact (Nat.add_le_add (by omega) cut).trans work
  · have fit := (block_fit j).2.1
    simp only [vectorCost,Schedule.size_fin]
    have cut := Nat.mul_le_mul_left r (Nat.mul_le_mul_left (3*(P+1)) Y.depth)
    exact (Nat.add_le_add (by omega) cut).trans work
  · simp only [vectorCost,Schedule.size_fin]
    have cut := Nat.mul_le_mul_left r (Nat.mul_le_mul_left (3*(P+1)) Z.depth)
    exact (Nat.add_le_add (by omega) cut).trans work

end Engine
end ThinMatmul.Aspect.Scale
