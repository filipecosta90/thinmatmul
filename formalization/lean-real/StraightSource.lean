import StraightLayers
import ThinMatmul.AllowedPaths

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
set_option maxHeartbeats 1000000

theorem Layers.source {hm : 0 < m} {v p : ℕ} (D : Layers hm I x y k r P b v p) :
    Nonempty (Source (budget r v b p) I x y k m) := by
  let F : ListForm (E m) (Target I x y k) r r := {
    extra := fun w i => Layer.run (cleared D.ax) (Transpose.basis (D.lx i)) (D.ports w).1
    choose := Sum.inr
    right := fun w j => Layer.run (cleared D.ay) (Transpose.basis (D.ly j)) (D.ports w).2.1
    output := fun w o => Layer.run (cleared D.az) (Transpose.basis (D.lz o)) (D.ports w).2.2 }
  have mul : F.multiple (tower m).D.embed ((m^(IntegralLayers.total D.ax D.ay D.az):ℕ):ℤ) := by
    intro i _ j _ o _
    have law := IntegralAlgebra.contract hm D.ax D.ay D.az _ _ _ _ _ (D.valid i j o)
    unfold contraction GradedExpansion.Plan.sumOn at law
    rw [List.map_map] at law
    refine Eq.trans ?_ law
    unfold ListForm.coeff sumOn
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    exact Lean.Grind.CommSemiring.mul_comm (F.output w o) (F.extra w i * F.right w j)
  refine ⟨⟨r,r,_,le_rfl,le_rfl,D.power,F,mul,?_⟩⟩
  intro h g good
  rcases (show h=1 ∧ g=1 from good) with ⟨rfl,rfl⟩
  let X := Layer.Sparse.vector (blocks I x y) blocks_nd D.sx D.nx (cleared D.ax) D.lx
    (fun w => (D.ports w).1)
  let Y := Layer.Sparse.vector (blocks I y k) blocks_nd D.sy D.ny (cleared D.ay) D.ly
    (fun w => (D.ports w).2.1)
  let Z := Layer.Sparse.vector (blocks I x k) blocks_nd D.sz D.nz (cleared D.az) D.lz
    (fun w => (D.ports w).2.2)
  let test := fun c => Height (orders m) c (2^b)
  obtain ⟨T,clean,cost,eq⟩ := augment (F:=F) X
    (Layer.Sparse.allowed test D.sx false _ D.bx) (Layer.Sparse.forward _ _ _ _ _ _ _)
  refine ⟨⟨T,Y,Z.transpose,eq,Layer.Sparse.forward _ _ _ _ _ _ _,
    Layer.Sparse.reverse_leg _ _ _ _ _ _ _⟩,⟨clean,
    Layer.Sparse.allowed test D.sy false _ D.by',
    PathBatch.trans_allowed Z (Layer.Sparse.allowed test D.sz false _ D.bz)⟩,
    cost.trans ((Nat.add_le_add_left ?_ _).trans D.wx), ?_, ?_⟩
  · have w := Layer.Sparse.vector_cost (blocks I x y) blocks_nd D.sx D.nx
      (cleared D.ax) D.lx (fun w => (D.ports w).1)
    simpa only [X,blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,
      cleared,List.length_map] using w
  · refine le_trans ?_ D.wy
    have w := Layer.Sparse.vector_cost (blocks I y k) blocks_nd D.sy D.ny
      (cleared D.ay) D.ly (fun w => (D.ports w).2.1)
    simpa only [Y,blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,
      cleared,List.length_map] using w
  · refine le_trans ?_ D.wz
    have w := Layer.Sparse.reverse_cost (blocks I x k) blocks_nd D.sz D.nz
      (cleared D.az) D.lz (fun w => (D.ports w).2.2)
    simpa only [Z,cleared,List.length_map] using w

end
end ThinMatmul.Aspect.Scale
