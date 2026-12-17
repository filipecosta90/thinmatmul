import Adaptive
import LiveOutside
namespace ThinMatmul.LiveCap.Inventory
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots Layout Plan)
open PackedBranch.Parallel (Method Flow Split)
open LiveChart (First chooseDeck weave peel classes)
open MultiState (Shape scheduled)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank History Policy Batch)
noncomputable section
variable {n d m s k I : ℕ} {hm : 0 < m} {A V W : Dots} {F G : Shapes s}
  {full pre es rs ts : List Stamp} {e : Stamp} {z : Adaptive}
  {j : Job} {u : Method (K hm) j} {x : Board s n k (full ++ ts) A}

namespace Inside
variable {y : Board s n k ((e::es) ++ ts) V}
    (b : Inside z x (e::es) y) (l : Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e u)

theorem restored_full {P : Type} (p : P) (v : Fin s → (glyph e).Slot)
    (ok : ∀ i, (v (l.position i)).1 = Split.bits l.active h i) :
    ∃ w, restored l h r w = (p,v) := by
  let E := point r.stamp r.second r.parameter
  have he (i : Fin j.batch.s) : (E (v (l.position i))).1 = Split.bits l.active h i := by
    have e := point_back r (E (v (l.position i)))
    change (E.symm _).1 = _ at e
    rw [Equiv.symm_apply_apply] at e
    exact e.symm.trans (ok i)
  have f (i : Fin j.batch.s) : ∃ x, (⟨Split.bits l.active h i,x⟩ : Glyph u) = E (v (l.position i)) := by
    generalize equ : E (v (l.position i)) = w
    have t := he i
    rw [equ] at t
    obtain ⟨b,w⟩ := w
    change b = _ at t
    subst b
    exact ⟨w,rfl⟩
  choose g hg using f
  refine ⟨(p,fun k => E (v (l.split.pos (.inr k))),g),Prod.ext rfl ?_⟩
  funext i
  apply E.injective
  change E (E.symm (l.split.join (fun k => ⟨Split.bits l.active h k,g k⟩)
    (fun k => E (v (l.split.pos (.inr k)))) i)) = _
  rw [Equiv.apply_symm_apply]
  have eq := l.split.at_read i
  cases ep : l.split.read i with
  | inl a =>
    rw [ep] at eq
    subst i
    simp only [MultiState.Split.join,l.split.at_pos,Sum.elim_inl]
    exact hg a
  | inr a =>
    rw [ep] at eq
    subst i
    simp only [MultiState.Split.join,l.split.at_pos,Sum.elim_inr]

theorem unwind_full (i : Fin 3) (p : (y i).P) (v : Fin s → (glyph e).Slot)
    (ok : i = j.batch.held → ∀ t, (v (l.position t)).1 = Split.bits l.active h t) :
    ∃ w, unwind y l h r i w = (p,v) := by
  by_cases eq : i = j.batch.held
  · subst i
    obtain ⟨w,e⟩ := restored_full l h r p v (ok rfl)
    let E := Equiv.cast (congrArg Shelf.P (held_advance y l h r))
    refine ⟨E.symm w,?_⟩
    unfold unwind
    simp only [dite_true]
    change restored l h r (E (E.symm w)) = _
    erw [Equiv.apply_symm_apply,e]
  have aux {X Y : Type} (ex : X = Y) (a : X ↪ Y) (h : HEq a (Function.Embedding.refl Y)) :
      Function.Surjective a := by
    subst X
    rw [eq_of_heq h]
    exact Function.surjective_id
  have ex : (Inventory.advance y l h r i).P = ((y i).P × (Fin s → (glyph e).Slot)) := by
    simp only [Inventory.advance,eq,↓reduceDIte,park]
  exact aux ex _ (unwind_other l h r i eq) (p,v)
end Inside
end
end ThinMatmul.LiveCap.Inventory
