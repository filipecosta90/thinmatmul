import Adaptive
import ChainRouteFlags
import ChainRouteBoard

/-! Peel the passive values of one completed frame back into the
previous passive values and the actual returned copy digits. This
is injective even before the matrix reader tests the class bits. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Layout Dots)
open PackedBranch.Parallel (Method Split)
open IntegralAlgebra (K)
open PackedHistory (Rank)
open LiveChart (chooseDeck useSecond)
open Adaptive (cfg)
noncomputable section
variable {m n s k : ℕ} {hm : 0 < m} {j : Job} {V : Dots} {P : Type}
    {z : Adaptive} {e : Stamp} {es : List Stamp} {u : Method (K hm) j}

private theorem retains {n m : ℕ} {a b : Bool} (e : ReaderSwap.Digit a n = ReaderSwap.Digit b m)
    (eq : n = m) (same : a = b) (x : ReaderSwap.Digit b m) :
    ((Equiv.cast e).symm x).1 = x.1 := by
  subst m b
  rfl

theorem point_back (r : Match (cfg n z) e u) (x : Glyph u) :
    ((point r.stamp r.second r.parameter).symm x).1 = x.1 := by
  have eq : (glyph e).n = u.n := by
    have pos := r.stamp.valid.1
    rw [r.parameter]; unfold glyph BlockVariance.Move.n; dsimp; omega
  exact retains (width_stamp r.stamp r.second r.parameter) eq r.second.symm x

variable (x : Board s n k (e::es) V) (l : Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e u)

def restored : Returned P l u h ↪ P × (Fin s → (glyph e).Slot) where
  toFun t :=
    let f : Fin j.batch.s → Glyph u := fun i => ⟨Split.bits l.active h i,t.2.2 i⟩
    (t.1,fun i => (point r.stamp r.second r.parameter).symm (l.split.join f t.2.1 i))
  inj' := by
    intro a b eq
    obtain ⟨same,g⟩ := Prod.mk.inj eq
    exact Prod.ext same (Prod.ext (funext fun i => by
      have h := (point r.stamp r.second r.parameter).symm.injective
        (congrFun g (l.split.pos (.inr i)))
      simp only [MultiState.Split.join,l.split.at_pos,Sum.elim_inr] at h
      exact h) (funext fun i => by
      have h := (point r.stamp r.second r.parameter).symm.injective (congrFun g (l.position i))
      simp only [Layout.position,MultiState.Split.join,l.split.at_pos,Sum.elim_inl] at h
      exact eq_of_heq (Sigma.mk.inj h).2))

theorem restored_flag (t : Returned P l u h) (i : Fin j.batch.s) :
    ((restored l h r t).2 (l.position i)).1 = Split.bits l.active h i := by
  simp only [restored,Function.Embedding.coeFn_mk,Layout.position,MultiState.Split.join,
    l.split.at_pos,Sum.elim_inl]
  exact point_back r ⟨_,t.2.2 i⟩

def unwind (i : Fin 3) :
    (advance x l h r i).P ↪ (x i).P × (Fin s → (glyph e).Slot) := by
  by_cases eq : i = j.batch.held
  · subst i
    exact (Equiv.cast (congrArg Shelf.P (held_advance x l h r))).toEmbedding.trans
      (restored l h r)
  · simp only [advance,eq,↓reduceDIte,park]
    exact Function.Embedding.refl _

theorem unwind_held (t : (advance x l h r j.batch.held).P) (i : Fin j.batch.s) :
    ((unwind x l h r j.batch.held t).2 (l.position i)).1 = Split.bits l.active h i := by
  let q := Equiv.cast (congrArg Shelf.P (held_advance x l h r))
  unfold unwind
  simp only [dite_true]
  exact restored_flag l h r (P:=(x j.batch.held).P) (q t) i

end
end ThinMatmul.LiveCap.Inventory
