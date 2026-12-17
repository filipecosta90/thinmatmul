import StraightOrders
import ThinMatmul.SparsePorts
import ThinMatmul.BoundedBankBuild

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

theorem augment {F : ListForm (E m) (Target I x y k) r r}
    (X : Network (E m) (GroupedRect.Combine.Block I x y) (Fin r))
    (safe : BoundedBank.Allowed (fun c => Height (orders m) c (2^b)) X.gates)
    (ok : ∀ Z i, X.eval Z i = sumOn (blocks I x y).entries (fun j => F.extra i j * Z j)) :
    ∃ T : Network (E m) (Grid 1 1 × GroupedRect.Combine.Block I x y) (Grid 1 1 × Keys I x y r),
      CoordinateBatchHeight.Small (tower m).D T.gates b ∧ T.cost ≤ I*(x*y)+X.cost ∧
      ∀ Z p h, T.eval Z (p,h) =
        sumOn (blocks I x y).entries (fun j => F.row h j * Z (p,j)) := by
  let s := (grid 1 1).pair (blocks I x y)
  have nd : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  let A := BoundedBank.Safe.start (K:=E m) (fun c => Height (orders m) c (2^b)) s nd
  let u : Grid 1 1 := (0,0)
  obtain ⟨V,w,up,done⟩ := A.call X (fun Z j => Z (u,j))
    (fun j => GroupedRect.Bank.initial _ s nd (u,j)) safe
  let out := fun (Z : Grid 1 1 × GroupedRect.Combine.Block I x y → E m) (p : Grid 1 1 × Keys I x y r) =>
    sumOn (blocks I x y).entries (fun j => F.row p.2 j * Z (p.1,j))
  have reads : ∀ p, V.Has (fun Z => out Z p) := by
    rintro ⟨i,q⟩
    have eq : i = u := Subsingleton.elim _ _
    subst i
    cases q with
    | inl j =>
      obtain ⟨l,h⟩ := up _ (GroupedRect.Bank.initial _ s nd (u,j))
      refine ⟨l,fun Z => (h Z).trans ?_⟩
      refine (MultiTensor.pick _ blocks_nd j ((blocks I x y).covers j) (fun z => Z (u,z))).symm.trans ?_
      apply MultiTensor.congr_sum
      intro z _
      change MultiTensor.delta (K:=E m) j z * Z (u,z) = F.row (.inl j) z * Z (u,z)
      simp only [ListForm.row,MultiTensor.delta]
      grind
    | inr j =>
      obtain ⟨l,h⟩ := done j
      exact ⟨l,fun Z => (h Z).trans (ok (fun z => Z (u,z)) j)⟩
  obtain ⟨T,eq,ev,h⟩ := V.finish ((grid 1 1).pair (keys I x y r))
    (Dense.distinct_pair _ _ grid_nd keys_nd) out reads
  refine ⟨T,h,eq.trans_le (w.trans ?_),fun Z p q => congrFun (congrFun ev Z) (p,q)⟩
  change s.size + X.cost ≤ _
  simp [s,blocks]

end
end ThinMatmul.Aspect.Scale
