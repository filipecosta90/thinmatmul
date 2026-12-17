import StraightLayers
import StraightPlainSource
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
section
variable {m I x y k r n d b P : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))
set_option maxHeartbeats 1000000

open GroupedRect (Bank)
def augmentCode {F : ListForm (E m) (Target I x y k) r r}
    (X : Network (E m) (GroupedRect.Combine.Block I x y) (Fin r))
    (safe : BoundedBank.Allowed (fun c => Height (orders m) c (2^b)) X.gates)
    (ok : ∀ Z i, X.eval Z i = sumOn (blocks I x y).entries (fun j => F.extra i j * Z j)) :
    {T : Network (E m) (Grid 1 1 × GroupedRect.Combine.Block I x y) (Grid 1 1 × Keys I x y r) //
      CoordinateBatchHeight.Small (tower m).D T.gates b ∧ T.cost ≤ I*(x*y)+X.cost ∧
      ∀ Z p h, T.eval Z (p,h) =
        sumOn (blocks I x y).entries (fun j => F.row h j * Z (p,j))} := by
  let s := (grid 1 1).pair (blocks I x y)
  have nd : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  let A := (Bank.start (E m) s nd).N
  let u : Grid 1 1 := (0,0)
  let f := fun j : GroupedRect.Combine.Block I x y => Sum.inl (β:=Unit) (u,j)
  let V := Bank.graft A X f
  let T := Bank.ports V ((grid 1 1).pair (keys I x y r))
    (Dense.distinct_pair _ _ grid_nd keys_nd)
    (fun p => p.2.elim (fun i => Sum.inl (f i)) Sum.inr)
  refine ⟨T,BoundedBank.graft A X f (fun _ _ h => False.elim (List.not_mem_nil h)) safe,?_,?_⟩
  · change V.cost ≤ _
    erw [Bank.graft_cost]
    change s.size + X.cost ≤ _
    simp [s,blocks]
  intro Z p h
  have init : A.eval Z ∘ f = fun j => Z (u,j) := by
    funext j
    change Transpose.scatter (fun i => Sum.inl (β:=Unit) i) Z s.entries (.inl (u,j)) = Z (u,j)
    rw [GroupedRect.scatter_at (s.either Dense.one) A.distinct]
    refine Eq.trans ?_ (MultiTensor.pick _ nd _ (s.covers _) Z)
    apply MultiTensor.congr_sum
    intro i _
    rw [Lean.Grind.CommSemiring.mul_comm]
    simp [MultiTensor.delta]
  have e : p = u := Subsingleton.elim _ _
  subst p
  cases h with
  | inl j =>
    refine (GroupedRect.Bank.old A X f Z (f j)).trans ((congrFun init j).trans ?_)
    refine (MultiTensor.pick _ blocks_nd j ((blocks I x y).covers j) (fun z => Z (u,z))).symm.trans ?_
    apply MultiTensor.congr_sum
    intro z _
    change MultiTensor.delta (K:=E m) j z * Z (u,z) = F.row (.inl j) z * Z (u,z)
    simp only [ListForm.row,MultiTensor.delta]
    grind
  | inr j =>
    refine (GroupedRect.Bank.fresh A X f Z j).trans ?_
    rw [init]
    exact ok _ j

def eraseSteps {hm : 0 < m} {S : Type} (l : StepList hm S P) : List (Layer.Step (E m) S P) :=
  l.map (fun f s => IntegralLayers.coeffs (fun x => x.cleared) (f.rows s))
def charges {hm : 0 < m} {S : Type} (l : StepList hm S P) :=
  (l.map fun f => f.exponent).sum

def Layers.supplied {hm : 0 < m} {v p : ℕ} (D : Layers hm I x y k r P b v p) :
    Σ S : Source (budget r v b p) I x y k m, {B : Batch S.list 1 1 // S.Good B} := by
  let F : ListForm (E m) (Target I x y k) r r := {
    extra := fun w i => Layer.run (eraseSteps D.ax) (Transpose.basis (D.lx i)) (D.ports w).1
    choose := Sum.inr
    right := fun w j => Layer.run (eraseSteps D.ay) (Transpose.basis (D.ly j)) (D.ports w).2.1
    output := fun w o => Layer.run (eraseSteps D.az) (Transpose.basis (D.lz o)) (D.ports w).2.2 }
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
  let X := Layer.Sparse.vector (blocks I x y) blocks_nd D.sx D.nx (eraseSteps D.ax) D.lx
    (fun w => (D.ports w).1)
  let Y := Layer.Sparse.vector (blocks I y k) blocks_nd D.sy D.ny (eraseSteps D.ay) D.ly
    (fun w => (D.ports w).2.1)
  let Z := Layer.Sparse.vector (blocks I x k) blocks_nd D.sz D.nz (eraseSteps D.az) D.lz
    (fun w => (D.ports w).2.2)
  let test := fun c => Height (orders m) c (2^b)
  obtain ⟨T,clean,cost,eq⟩ := augmentCode (F:=F) X
    (Layer.Sparse.allowed test D.sx false _ D.bx) (Layer.Sparse.forward _ _ _ _ _ _ _)
  let B : Batch F 1 1 := ⟨T,Y,Z.transpose,eq,Layer.Sparse.forward _ _ _ _ _ _ _,
    Layer.Sparse.reverse_leg _ _ _ _ _ _ _⟩
  have good : CoordinateBatchHeight.Heights (tower m).D B b b b ∧
      B.first.cost ≤ v ∧ B.right.cost ≤ v ∧ B.decode.cost ≤ v := by
    refine ⟨⟨clean,
      Layer.Sparse.allowed test D.sy false _ D.by',
      PathBatch.trans_allowed Z (Layer.Sparse.allowed test D.sz false _ D.bz)⟩,
      cost.trans ((Nat.add_le_add_left ?_ _).trans D.wx), ?_, ?_⟩
    · have w := Layer.Sparse.vector_cost (blocks I x y) blocks_nd D.sx D.nx
        (eraseSteps D.ax) D.lx (fun w => (D.ports w).1)
      simpa only [X,blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,
        eraseSteps,List.length_map] using w
    · refine le_trans ?_ D.wy
      have w := Layer.Sparse.vector_cost (blocks I y k) blocks_nd D.sy D.ny
        (eraseSteps D.ay) D.ly (fun w => (D.ports w).2.1)
      simpa only [B,Y,blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,
        eraseSteps,List.length_map] using w
    · refine le_trans ?_ D.wz
      have w := Layer.Sparse.reverse_cost (blocks I x k) blocks_nd D.sz D.nz
        (eraseSteps D.az) D.lz (fun w => (D.ports w).2.2)
      simpa only [B,Z,eraseSteps,List.length_map] using w
  refine ⟨⟨r,r,charges D.ax + charges D.ay + charges D.az,le_rfl,le_rfl,D.power,F,mul,?_⟩,B,good⟩
  intro h g allowed
  rcases (show h=1 ∧ g=1 from allowed) with ⟨rfl,rfl⟩
  exact ⟨B,good⟩

end
end ThinMatmul.Aspect.Scale
