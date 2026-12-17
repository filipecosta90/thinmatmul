import TraceInput
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer Straight WordRAM.Flat
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch)
variable {I x y k r e u v z : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

def stored {X Y : Type} (P : Transpose.Network ℤ X Y) :=
  P.inputs.size + P.gates.length ≤ 4*P.cost

theorem size_le {X Y : Type} [Fintype Y] (P : Transpose.Network ℤ X Y) (ok : stored P) :
    (freeze P).size ≤ 4*P.cost + Fintype.card Y := by
  rw [frozen_size]
  apply Nat.add_le_add ok
  classical
  unfold Schedule.size
  rw [← List.toFinset_card_of_nodup P.outDistinct]
  exact Finset.card_le_univ _

def space (z : ℕ) := 1+z+z+z+z+z+z+z+z+z +
  (4*z + z*z*(z*(z*z)+z)) + (4*z+z) + (4*z+z*(z*z))

theorem footprint {F : ListForm ℤ (Target I x y k) r e} {B : Batch F u v}
    (size : stored B.first ∧ stored B.right ∧ stored B.decode)
    (hi : I ≤ z) (hx : x ≤ z) (hy : y ≤ z) (hk : k ≤ z) (hr : r ≤ z) (he : e ≤ z)
    (hu : u ≤ z) (hv : v ≤ z)
    (c : B.first.cost ≤ z) (d : B.right.cost ≤ z) (f : B.decode.cost ≤ z) :
    (frame F B).size ≤ space z := by
  have i := size_le _ size.1
  have j := size_le _ size.2.1
  have l := size_le _ size.2.2
  simp only [GroupedRect.Combine.Keys,GroupedRect.Combine.Block,FiniteFormula.Grid,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at i j l
  rw [Frame.size,(frame F B).length]
  unfold space
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ (i.trans ?_)) (j.trans ?_)) (l.trans ?_)
  all_goals gcongr

end ThinMatmul.Cascade.Compile
