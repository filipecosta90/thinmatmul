import StraightAlgebraCost

/-! Clearing a register is free in the arithmetic metric. At projection
it is a change of address. Every clear emitted by a dense update has
three paying instructions in its row. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThinMatmul.BatchBuilder
open Transpose GroupedRect GroupedRect.Combine IntegralList GroupedCopies
variable {I O R J T : Type} {a t : ℕ}

def SparseClears (N : Network ℤ I O) :=
  N.gates.length ≤ 2*(N.gates.map Gate.cost).sum

namespace SparseClears
theorem ports {P : Network ℤ I O} (h : SparseClears P) (s : Schedule J)
    (nd : s.entries.Nodup) (f : J → O) : SparseClears (Bank.ports P s nd f) := h

theorem start_ok [DecidableEq I] (s : Schedule I) (nd : s.entries.Nodup) :
    SparseClears (start s nd) := Nat.le_refl 0

theorem link {P : Network ℤ I J} {Q : Network ℤ J T}
    (h : SparseClears P) (k : SparseClears Q) : SparseClears (Link.link P Q) := by
  unfold SparseClears at *
  simp only [Link.link,List.length_append,List.length_map,List.map_append,List.sum_append,
    Link.move_cost,Link.bridge_cost]
  omega

theorem graft {P : Network ℤ I O} {Q : Network ℤ J T}
    (h : SparseClears P) (k : SparseClears Q) (f : J → O) : SparseClears (Bank.graft P Q f) :=
  link (ports h Q.inputs Q.inDistinct f) k

theorem adjoint {P : Network ℤ I O} (h : SparseClears P) : SparseClears P.transpose := by
  have e : Gate.cost ∘ (@Gate.transpose ℤ P.Reg) = Gate.cost := funext Gate.cost_transpose
  simp only [SparseClears,Network.transpose,List.length_map,List.length_reverse,List.map_map,
    e,List.map_reverse,List.sum_reverse]
  exact h

theorem dense [DecidableEq I] [DecidableEq O] (s : Schedule I) (u : Schedule O)
    (nd : s.entries.Nodup) (nu : u.entries.Nodup) (M : O → I → ℤ) :
    SparseClears (Dense.network s u nd nu M) := by
  change (Dense.program s M u.entries).length ≤ 2*((Dense.program s M u.entries).map Gate.cost).sum
  generalize u.entries = l
  induction l with
  | nil => simp [Dense.program]
  | cons o l ih =>
    have b : (Dense.row M o s.entries).length = 4*s.entries.length := by
      simp [Dense.row,List.length_flatMap,mul_comm]
    rw [show Dense.program s M (o::l) = Dense.row M o s.entries ++ Dense.program s M l from rfl,
      List.length_append,List.map_append,List.sum_append,b,Dense.row_cost]
    omega

theorem forked [DecidableEq I] (s : Schedule I) (nd : s.entries.Nodup)
    {P : Network ℤ I J} {Q : Network ℤ I T} (h : SparseClears P) (k : SparseClears Q)
    (p : Schedule O) (hp : p.entries.Nodup) (f : O → J ⊕ T) :
    SparseClears (fork s nd P Q p hp f) :=
  ports (graft (graft (start_ok s nd) h Sum.inl) k (Sum.inl ∘ Sum.inl)) _ _ _

section
open Cells
variable {A : Type} [Lean.Grind.CommRing A] (D : Copies.Coordinates ℤ A a)

theorem combine_ok [DecidableEq R] {B : Cells I R a} (h : SparseClears B.N)
    (r : R) (y : Fin a → B.O) (c : Fin a → ℤ) :
    SparseClears (B.combine r y c).N :=
  graft h (dense _ _ _ _ _) _

theorem writing [DecidableEq R] {B : Cells I R a} (h : SparseClears B.N) (gs : List (Gate A R)) :
    SparseClears (gs.foldl (write D) B).N := by
  induction gs generalizing B with
  | nil => exact h
  | cons g gs ih =>
    rw [List.foldl_cons]
    apply ih
    cases g with
    | clear => exact h
    | add | sub => exact combine_ok h _ _ _
    | scale => exact graft h (dense _ _ _ _ _) _

theorem loading [DecidableEq R] {B : Cells I R a} (h : SparseClears B.N)
    (f : I → R) (xs : List I) :
    SparseClears (xs.foldl (inject D f) B).N := by
  induction xs generalizing B with
  | nil => exact h
  | cons i xs ih =>
    rw [List.foldl_cons]
    exact ih (combine_ok h _ _ _)

theorem lifted [DecidableEq I] (P : Network A I O) : SparseClears (lift D P).N := by
  let _ := P.eqReg
  unfold Cells.lift
  exact writing _ (loading _ (B:=init P.inputs P.inDistinct)
    (start_ok P.inputs P.inDistinct) P.input P.inputs.entries) _

theorem stacked (W : Fin t → Fin a → ℤ) (l : List (Fin t)) (P : Network ℤ I O)
    (f : Fin t → Fin a → O) (out : Fin t → O) (h : SparseClears P) :
    SparseClears (stack W l P f out) := by
  induction l generalizing O with
  | nil => exact ports h _ _ _
  | cons i l ih =>
    rw [stack]
    exact ih _ _ _ (graft h (dense _ _ _ _ _) _)
end

end SparseClears
end ThinMatmul.BatchBuilder
