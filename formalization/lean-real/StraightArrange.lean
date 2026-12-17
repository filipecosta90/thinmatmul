import StraightIndependent
import StraightRename

/-! Number the product wires by a bounded scan of their schedule. -/
namespace ThinMatmul.Straight
variable {I a b c d e f : Nat}
def arrange (P : MM a b c) [DecidableEq P.W] (hp : 0 < P.products) (hi : 0 < I) :
    Tray P.W I (ScanCost.cutoff P.products I) := by
  let read := fun q : Nat => P.wires.entries.get (if h : q<P.products then ⟨q,h⟩ else ⟨0,hp⟩)
  let slot := fun w : P.W => (⟨P.wires.entries.idxOf w,List.idxOf_lt_length_iff.mpr (P.wires.covers w)⟩ : Fin P.products)
  let fit : P.products ≤ ScanCost.cutoff P.products I * I :=
    (ScanCost.cutoff_le_iff hi).mp (Nat.le_refl _)
  refine ⟨fun i j => read (i.val * I + j.val),fun w =>
    (⟨(slot w).val / I,(Nat.div_lt_iff_lt_mul hi).mpr (Nat.lt_of_lt_of_le (slot w).isLt fit)⟩,
     ⟨(slot w).val % I,Nat.mod_lt _ hi⟩),?_⟩
  intro w
  simp only [read,Nat.div_add_mod',dite_eq_left (show (slot w).val<P.products from (slot w).isLt)]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (P.wires.covers w))


end ThinMatmul.Straight
