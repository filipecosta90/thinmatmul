import Adaptive
import RouteDeck
import LiveOutside
namespace ThinMatmul.LiveCap.Inventory
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots Layout Plan)
open PackedBranch.Parallel (Method Flow Split)
open LiveChart (First chooseDeck weave peel classes token Token deckRow Keeps split_at keeps_iff)
open MultiState (Shape scheduled)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank History Policy Batch)
noncomputable section
variable {n d m s k I : ℕ} {hm : 0 < m} {A V W : Dots} {F G : Shapes s}
  {full pre es rs ts : List Stamp} {e : Stamp} {z : Adaptive}
  {j : Job} {u : Method (K hm) j} {x : Board s n k (full ++ ts) A}
  {y : Board s n k ((e::es) ++ ts) V}


abbrev Temp (y : Board s n k ((e::es) ++ ts) V) (i : Fin 3) :=
  (y i).P × Pending s n k (es ++ ts)

abbrev enters (y : Board s n k ((e::es) ++ ts) V) (r : Match (cfg n z) e u) :=
  opening u (y j.batch.held).w (V:=V) (y j.batch.held).addr (slot r)

abbrev enum (y : Board s n k ((e::es) ++ ts) V) (i : Fin 3) :=
  pair (y i).addrP.code (Numeral.pending s n k (es ++ ts)).code

abbrev exits (y : Board s n k ((e::es) ++ ts) V) (a : Layout s j)
    (h : Rank j.batch) (r : Match (cfg n z) e u) :=
  result a u (y j.batch.held).w (enum y j.batch.held) (enters y r) h

abbrev Register (x : Board s n k (full ++ ts) A) (i : Fin 3) :=
  Spare (x i) × Deck s full × (Fin s → ℕ)

namespace Inside
def record {y : Board s n k (es ++ ts) V} (b : Inside z x es y) (i : Fin 3)
    (l : Fin (V i)) : Register x i :=
  let a := b.unpack i l
  (a.1,a.2.1,fun j => (a.2.2 j).val)

variable (b : Inside z x (e::es) y) (a : Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e u)

def form (i : Fin 3) (w : Temp y i) (c : Fin s → (glyph e).Slot)
    (M : Fin s → ℕ) : Register x i :=
  let q := peel s ts es w.2.1
  let a := b.pull i (w.1,c,q.1)
  ((a.1,q.2,w.2.2),a.2,M)

def accept (r : Match (cfg n z) e u) (d : Fin s → Glyph u) : Fin s → (glyph e).Slot :=
  fun i => (point r.stamp r.second r.parameter).symm (d i)

def returnDigits (d : Fin a.t → Glyph u) (q : Class a u h) :=
  a.split.join (fun i => (⟨Split.bits a.active h i,q i⟩ : Glyph u)) d

theorem enter_record (old : Input (Temp y j.batch.held) u (y j.batch.held).w) :
    b.record j.batch.held (enters y r old) =
      b.form j.batch.held old.1 (accept r old.2.1) (fun i => (old.2.2 i).val) := by
  let i := j.batch.held
  let q := (old.1.1,(slot (s:=s) (k:=k) (es:=es++ts) r).symm (old.2.1,old.1.2),old.2.2)
  let act (w : (y i).P × Pending s n k (e::es ++ ts) × Fields (y i).w) :=
    let a := (peel s ts (e::es) w.2.1.1)
    let v := b.pull i (w.1,a.1)
    ((v.1,a.2,w.2.1.2),v.2,fun j => (w.2.2 j).val)
  exact congrArg act ((y i).addr.symm_apply_apply q)

private theorem unwind_eq :
    HEq (unwind y a h r j.batch.held) (restored (P := (y j.batch.held).P) a h r) := by
  unfold unwind
  simp only [dite_true]
  have aux {A B C : Type} (eq : A = B) (t : B ↪ C) :
      HEq ((Equiv.cast eq).toEmbedding.trans t) t := by cases eq; rfl
  exact aux _ _

theorem exit_record (new : Output (Temp y j.batch.held) a u (y j.batch.held).w h) :
    (b.advance a h r).record j.batch.held (exits y a h r new) =
      b.form j.batch.held new.1.1 (accept r (returnDigits a h new.1.2.1 new.1.2.2))
        (fun i => (new.2 i).val) := by
  let i := j.batch.held
  let go (Z : Shelf s n k (es ++ ts) ((play y a r).leave a h i))
      (un : Z.P ↪ (y i).P × (Fin s → (glyph e).Slot)) : Register x i :=
    let q := shell Z (exits y a h r new)
    let t := un q.1.1
    let v := b.pull i (t.1,t.2,q.2.1)
    ((v.1,q.1.2),v.2,fun j => (q.2.2 j).val)
  change go (Inventory.advance y a h r i) (unwind y a h r i) = _
  have change_shelf {Z Z' : Shelf s n k (es ++ ts) ((play y a r).leave a h i)}
      (he : Z = Z') (s : Z.P ↪ (y i).P × (Fin _ → (glyph e).Slot))
      (t : Z'.P ↪ (y i).P × (Fin _ → (glyph e).Slot)) (hu : HEq s t) : go Z s = go Z' t := by
    subst Z'; cases eq_of_heq hu; rfl
  refine (change_shelf (held_advance y a h r) _ _ (unwind_eq a h r)).trans ?_
  let act (w : Output (Temp y i) a u (y i).w h) :=
    b.form i w.1.1 (accept r (returnDigits a h w.1.2.1 w.1.2.2)) (fun t => (w.2 t).val)
  exact congrArg act ((exits y a h r).symm_apply_apply new)

end Inside
end
end ThinMatmul.LiveCap.Inventory
