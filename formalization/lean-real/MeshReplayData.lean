import MeshReplay

/-! The data of a source do not include a localization, field operations,
or proof-dependent branches. Read the three cleared step lists from
the array, generate their forward networks, and transpose the third. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6100
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace.Replay
open Scale IntegralAlgebra IntegralPlain
open IntegralList (ListForm)
open GroupedCopies (Target)
open GroupedRect (Bank)
open GroupedRect.Combine (Batch Keys blocks blocks_nd keys keys_nd)
open FiniteFormula (Grid grid grid_nd)
open Transpose (Network basis)
open ScanCircuit (sumOn)
variable {m I x y k r P b v p : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

abbrev Region := GroupedRect.Combine.Block
abbrev Stages (m r P : ℕ) := List (Layer.Step (E m) (Fin r) P)

structure Data (m I x y k r : ℕ) where
  exponent : ℕ
  form : ListForm (E m) (Target I x y k) r r
  first : Network (E m) (Grid 1 1 × Region I x y) (Grid 1 1 × Keys I x y r)
  right : Network (E m) (Region I y k) (Fin r)
  decode : Network (E m) (Fin r) (Region I x k)

structure Data.Legal (D : Data m I x y k r) (v b p : ℕ) : Prop where
  power : D.exponent ≤ p
  valid : D.form.multiple (tower m).D.embed ((m^D.exponent : ℕ):ℤ)
  left : ∀ X i j, D.first.eval X (i,j) =
    sumOn (blocks I x y).entries (fun a => D.form.row j a * X (i,a))
  middle : ∀ Y w, D.right.eval Y w =
    sumOn (blocks I y k).entries (fun i => D.form.right w i * Y i)
  last : ∀ Z o, D.decode.eval Z o =
    sumOn (List.finRange r) (fun w => D.form.output w o * Z w)
  heights : CoordinateBatchHeight.Heights (tower m).D
    (⟨D.first,D.right,D.decode,left,middle,last⟩ : GroupedRect.Combine.Batch D.form 1 1) b b b
  bounds : D.first.cost ≤ v ∧ D.right.cost ≤ v ∧ D.decode.cost ≤ v

abbrev PackedSource (m I x y k r v b p : ℕ) :=
  Σ S : Source (budget r v b p) I x y k m, {B : GroupedRect.Combine.Batch S.list 1 1 // S.Good B}

def Data.supply (D : Data m I x y k r) (h : D.Legal v b p) : PackedSource m I x y k r v b p := by
  let A : GroupedRect.Combine.Batch D.form 1 1 := ⟨D.first,D.right,D.decode,h.left,h.middle,h.last⟩
  refine ⟨⟨r,r,D.exponent,le_rfl,le_rfl,h.power,D.form,h.valid,?_⟩,A,h.heights,h.bounds⟩
  intro u w allowed
  rcases (show u=1 ∧ w=1 from allowed) with ⟨rfl,rfl⟩
  exact ⟨A,h.heights,h.bounds⟩

def loads (D : Connections I x y k r) (X Y Z : Stages m r P) (exponent : ℕ) :
    Data m I x y k r := by
  let F : ListForm (E m) (Target I x y k) r r := {
    extra := fun w i => Layer.run X (Transpose.basis (D.X i)) (D.port w).1
    choose := Sum.inr
    right := fun w j => Layer.run Y (Transpose.basis (D.Y j)) (D.port w).2.1
    output := fun w o => Layer.run Z (Transpose.basis (D.Z o)) (D.port w).2.2 }
  let U := Layer.Sparse.vector (blocks I x y) blocks_nd (Schedule.fin r)
    (List.nodup_finRange _) X D.X (fun w => (D.port w).1)
  let V := Layer.Sparse.vector (blocks I y k) blocks_nd (Schedule.fin r)
    (List.nodup_finRange _) Y D.Y (fun w => (D.port w).2.1)
  let W := Layer.Sparse.vector (blocks I x k) blocks_nd (Schedule.fin r)
    (List.nodup_finRange _) Z D.Z (fun w => (D.port w).2.2)
  let s := (grid 1 1).pair (blocks I x y)
  have nd := Dense.distinct_pair (grid 1 1) (blocks I x y) grid_nd blocks_nd
  let A := (Bank.start (E m) s nd).N
  let f := fun j : Region I x y => Sum.inl (β:=Unit) (((0,0):Grid 1 1),j)
  let T := Bank.ports (Bank.graft A U f) ((grid 1 1).pair (GroupedRect.Combine.keys I x y r))
    (Dense.distinct_pair _ _ grid_nd keys_nd)
    (fun p => p.2.elim (fun i => Sum.inl (f i)) Sum.inr)
  exact ⟨exponent,F,T,V,W.transpose⟩

def replay (I x y k P : ℕ) (hr : 0 < r) (T : Table r m) (exponent : ℕ) :=
  loads (pins I x y k hr T.writes) (T.X.map (readStep P)) (T.Y.map (readStep P))
    (T.Z.map (readStep P)) exponent

theorem unpack {hm : 0<m} (hr : 0<r) (q : Connections I x y k r)
    (X Y Z : StepList hm (Fin r) P) (e : ℕ) :
    replay I x y k P hr
      ⟨assignments q.X q.Y q.Z q.port,written X,written Y,written Z⟩ e =
      loads q (eraseSteps X) (eraseSteps Y) (eraseSteps Z) e := by
  simp only [replay,pins_ok,steps_ok]

end ThinMatmul.Aspect.Mesh.Trace.Replay
