import Adaptive
import LiveInside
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

theorem unwind_other (i : Fin 3) (ne : i ≠ j.batch.held) :
    HEq (unwind y l h r i) (Function.Embedding.refl ((y i).P × (Fin s → (glyph e).Slot))) := by
  unfold unwind
  rw [dite_eq_right ne]
  have aux {A B : Type} (e : A = B) (x : B) : HEq (e.mpr x) x := by cases e;rfl
  exact aux _ _

private theorem parked {v' : ℕ} (i : Fin 3) (w : v' = V i) (a : Shelf s n k (es++ts) v')
    (g : a.P ↪ (y i).P × (Fin s → (glyph e).Slot)) (ha : a = park (y i) w)
    (hg : HEq g (Function.Embedding.refl ((y i).P × (Fin s → (glyph e).Slot))))
    (new : Fin v') :
    let L := shell (y i) (Fin.cast w new)
    let R := shell a new
    let q := g R.1.1
    L.1.1 = q.1 ∧ L.1.2 = R.1.2 ∧ L.2.1 = (q.2,R.2.1) ∧ ∀ j, (L.2.2 j).val = (R.2.2 j).val := by
  subst a
  have eq : g = Function.Embedding.refl ((y i).P × (Fin s → (glyph e).Slot)) := eq_of_heq hg
  subst g
  exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem unpack_other (i : Fin 3) (ne : i ≠ j.batch.held)
    (old : Fin (V i)) (new : Fin ((play y l r).leave l h i)) (eq : old.val = new.val) :
    (b.unpack i old).1 = ((b.advance l h r).unpack i new).1 ∧
    (b.unpack i old).2.1 = ((b.advance l h r).unpack i new).2.1 ∧
    ∀ j, ((b.unpack i old).2.2 j).val = (((b.advance l h r).unpack i new).2.2 j).val := by
  have w : (play y l r).leave l h i = V i := by
    simp only [PackedBranch.Parallel.Frame.leave,PackedBranch.place,ne,↓reduceIte]
  have back : old = Fin.cast w new := Fin.ext eq
  subst old
  have ha : Inventory.advance y l h r i = park (y i) w := by
    simp only [Inventory.advance,ne,↓reduceDIte]
  obtain ⟨eqp,eqd,eqw,eqh⟩ := parked (y:=y) i w _ _ ha (unwind_other l h r i ne) new
  have e := congrArg (b.pull i) (congrArg₂ Prod.mk eqp eqw)
  obtain ⟨u,v⟩ := Prod.mk.inj e
  exact ⟨congrArg₂ Prod.mk u eqd,v,eqh⟩

end Inside
end
end ThinMatmul.LiveCap.Inventory
