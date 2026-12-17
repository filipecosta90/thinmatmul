import StraightAlgebraClears

/-! A linear bound on the full instruction lists traversed by the signed
emitter. This includes every clear in projection, merge and the scalar
compiler, even though arithmetic work alone ignores clear instructions. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ThinMatmul.BatchBuilder
open Transpose GroupedRect GroupedRect.Combine IntegralList GroupedCopies IntegerGates
variable {I O R J T : Type} {d x y z a r s e f u v : ℕ}

namespace SparseClears
theorem scaled [DecidableEq I] (p : Schedule I) (nd : p.entries.Nodup) (c : ℤ) :
    SparseClears (MergeBatch.scale p nd c) := by
  simp [SparseClears,MergeBatch.scale,Function.comp_def,Gate.cost]
  omega

theorem decoded [DecidableEq I] (p : Schedule I) (nd : p.entries.Nodup)
    {C : Network ℤ (Fin r) I} {D : Network ℤ (Fin s) I}
    (hc : SparseClears C) (hd : SparseClears D) (c : ℤ) :
    SparseClears (decoders p nd C D c) :=
  adjoint (forked p nd (adjoint (link hc (scaled p nd c))) (adjoint hd) _ _ _)

theorem digits_len (i : R) (t n : ℕ) : (digits i t n).length = bill (digits i t n)+1 := by
  induction t generalizing n with
  | zero => rw [digits]; split <;> simp [bill,Gate.cost]
  | succ t ih =>
    have h := ih (n/2)
    unfold bill at h
    rw [digits]; split <;> simp [bill,Gate.cost] <;> omega

theorem charge (gs : List (Gate ℤ R)) : bill gs ≤ bill (gs.flatMap expand) ∧
    (gs.flatMap expand).length ≤ 2*bill (gs.flatMap expand)+gs.length := by
  induction gs with
  | nil => simp [bill]
  | cons g gs ih =>
    have a : g.cost ≤ bill (expand g) ∧ (expand g).length ≤ 2*bill (expand g)+1 := by
      cases g with
      | clear | add | sub => simp [expand,bill,Gate.cost]
      | scale c i =>
        have h := digits_len i c.natAbs.log2 c.natAbs
        unfold bill at h
        rw [expand]
        split <;> simp [bill,Gate.cost] <;> omega
    unfold bill at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_append,
      List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem lowered {C : Network ℤ I O} (h : SparseClears C) :
    (lower C).inputs.size + (lower C).gates.length ≤ 4*(lower C).cost := by
  have h := show C.gates.length ≤ 2*bill C.gates from h
  obtain ⟨a,b⟩ := charge C.gates
  change C.inputs.size + (C.gates.flatMap expand).length ≤
    4*(C.inputs.size + bill (C.gates.flatMap expand))
  omega

end SparseClears

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable {F : ListForm ℤ (Target d x y z) r e} {G : ListForm ℤ (Target d x y z) s f}

def Regular (P : Batch F u v) := SparseClears P.first ∧ SparseClears P.right ∧ SparseClears P.decode

open SparseClears

theorem appends {P : Batch F u v} {Q : Batch G u v} (h : Regular P) (k : Regular Q) (c : ℤ) :
    Regular (append P Q c) :=
  ⟨forked _ _ h.1 k.1 _ _ _,forked _ _ h.2.1 k.2.1 _ _ _,decoded _ _ h.2.2 k.2.2 c⟩

theorem projected {A : Type} [Lean.Grind.CommRing A]
    {M : ListForm A (Target d x y z) r e} (D : Copies.Coordinates ℤ A a)
    (P : Batch M u v) : Regular (project D P) := by
  refine ⟨ports (lifted D P.first) _ _ _,ports (lifted D P.right) _ _ _,?_⟩
  unfold project
  dsimp only [Cells.decode,Cells.lastRows]
  exact adjoint (stacked _ _ _ _ _ (lifted D P.decode.transpose))

variable (p : J → Piece (Target d x y z)) (C : ∀ j, Batch (p j).list u v) (l : List J)

theorem merged (h : ∀ j, Regular (C j)) : Regular (buildMap p C l) := by
  induction l with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0,Nat.le_refl 0⟩
  | cons j l ih => exact appends (h j) ih _

theorem emitted (h : ∀ j, Regular (C j)) :
    let Q := plainMap p C l
    Q.first.inputs.size + Q.first.gates.length ≤ 4*Q.first.cost ∧
    Q.right.inputs.size + Q.right.gates.length ≤ 4*Q.right.cost ∧
    Q.decode.inputs.size + Q.decode.gates.length ≤ 4*Q.decode.cost := by
  have r := merged p C l h
  exact ⟨lowered r.1,lowered r.2.1,lowered r.2.2⟩

end ThinMatmul.BatchBuilder
