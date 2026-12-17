import ThinMatmul.GroupedRectTable
import ThinMatmul.GroupedRectCombined

/-! Recover the ordinary input entries at no additional charge and
select the exceptional rows by their scheduled keys. Selection requires
membership in the actual list, even for a row whose value is zero. -/
namespace ThinMatmul.GroupedRect.Combine
open Lean.Grind Std ScanCircuit Transpose WeightedScan WindowPower Layer
open GroupedCopies IntegralList FiniteFormula
universe w h
variable {K : Type w} [CommRing K] {S J : Type} [DecidableEq S] [DecidableEq J]
  {P B t : Nat} {A : Type h} [Field A] [LE A] [DecidableLE A] {γ R : A}
  {d x y z r e u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Block d x y))

abbrev Inputs (u v d x y : Nat) := Grid u v × Block d x y
abbrev Rows (u v d x y e : Nat) := Grid u v × Keys d x y e

variable (F : ListForm K (Target d x y z) r e)

def First (M : Network K (Inputs u v d x y) (Rows u v d x y e)) :=
  ∀ X p q, M.eval X (p,q) = sumOn (blocks d x y).entries (fun j => F.row q j * X (p,j))

theorem ordinary (X : Inputs u v d x y → K) (p : Grid u v) (i : Block d x y) :
    sumOn (blocks d x y).entries (fun j => F.row (.inl i) j * X (p,j)) = X (p,i) := by
  refine Eq.trans ?_ (MultiTensor.pick _ blocks_nd i ((blocks d x y).covers _)
    (fun j => X (p,j)))
  apply MultiTensor.congr_sum
  intro j _
  simp only [ListForm.row,MultiTensor.delta,eq_comm]
  congr 2
  exact propext eq_comm

theorem first_network (W : Nat)
    (ready : ∀ D : Bank K (Inputs u v d x y), (∀ i, D.Has (fun X => X i)) →
      D.Builds W (fun V => ∀ (p : Grid u v) (i : Fin e), V.Has (fun X =>
        sumOn (blocks d x y).entries (fun j => F.extra i j * X (p,j))))) :
    ∃ M : Network K (Inputs u v d x y) (Rows u v d x y e),
      First F M ∧ M.cost ≤ u*v*(d*(x*y)) + W := by
  let s := (grid u v).pair (blocks d x y)
  have hs : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  let D := Bank.start K s hs
  obtain ⟨V,hv,dv,out⟩ := ready D (Bank.initial K s hs)
  let Y := fun (X : Inputs u v d x y → K) (p : Rows u v d x y e) =>
    sumOn (blocks d x y).entries (fun j => F.row p.2 j * X (p.1,j))
  have hit (o : Rows u v d x y e) : V.Has (fun X => Y X o) := by
    obtain ⟨p,i⟩ := o
    cases i with
    | inl i =>
      have eq : (fun X => Y X (p,Sum.inl i)) = (fun X => X (p,i)) :=
        funext (fun X => ordinary F X p i)
      rw [eq]
      exact dv _ (Bank.initial K s hs _)
    | inr i => exact out p i
  obtain ⟨M,cost,eval⟩ := Bank.finish ((grid u v).pair (keys d x y e))
    (Dense.distinct_pair _ _ grid_nd keys_nd) Y hit
  refine ⟨M,by rw [First,eval]; intros; rfl,?_⟩
  rw [cost]
  change V.N.cost ≤ s.size + W at hv
  simpa only [s,blocks,Schedule.size_pair,Schedule.size_fin,grid_size] using hv

variable (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
    (n : Nat) (c : Code K γ R t)

abbrev Stored (t : Nat) (γ : A) := {j : Nat × List S // j ∈ cacheList bs a.slots t γ n}

theorem selected
    (X : (Inputs u v d x y → K) → Fin B → List J → K)
    (wired : ∀ i w, (∀ Z, X Z i w = 0) ∨ ∃ j, ∀ Z, X Z i w = Z j)
    (array : Grid u v → Fin B) (select : Fin e → Stored a bs n t γ)
    (rows : ∀ Z p i, lookup (select i).val (fun _ => 0)
      (Unpadded.fill a fs bs n c (X Z)) (array p) =
        sumOn (blocks d x y).entries (fun j => F.extra i j * Z (p,j))) :
    ∃ M : Network K (Inputs u v d x y) (Rows u v d x y e),
      First F M ∧ M.cost ≤ u*v*(d*(x*y)) + 2*Unpadded.cost a fs bs n c B := by
  apply first_network
  intro D ins
  have data (i : Fin B) (w : List J) : D.Has (fun Z => X Z i w) := by
    rcases wired i w with h | ⟨j,h⟩
    · simp only [h]; exact D.nil
    · simp only [h]; exact ins j
  obtain ⟨V,hv,dv,out⟩ := D.table a fs bs n c X data
  refine ⟨V,hv,dv,?_⟩
  intro p i
  simp only [← rows]
  exact out (select i).val.1 (select i).val.2 (array p)

end ThinMatmul.GroupedRect.Combine
