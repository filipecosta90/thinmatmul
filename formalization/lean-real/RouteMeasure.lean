import Adaptive
import RouteEyes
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


open ReaderPolicy.Shared (axis)
open LiveChart (useSecond second_iff)
open PackedBranch.Parallel.Test (raw turned Raw)
open scoped Classical

structure Measured (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (h : Rank j.batch) {P : Type}
    (old : Input P u w) (new : Output P a u w h)
    (X Y : Fin j.batch.s → ℕ) (t : ℕ) (d g : Eyes x I) : Prop where
  src : a.split.first d.M = X
  dst : a.split.first g.M = Y
  enter : ∀ i, d.U (axis j.batch) (a.position i) = (old.2.2 (a.position i)).val
  exit : ∀ i, g.U (axis j.batch) (a.position i) = (new.2 (a.position i)).val
  pre : ∀ i, (deckRow _ d.deck (a.position i))[t]? = some (token (old.2.1 (a.position i)))
  post : ∀ i, (deckRow _ g.deck (a.position i))[t]? =
    some (Split.bits a.active h i,(new.1.2.2 i).val)

namespace Inside
variable (b : Inside z x (e::es) y) (a : Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e u)
variable (old : Input (Temp y j.batch.held) u (y j.batch.held).w)
    (new : Output (Temp y j.batch.held) a u (y j.batch.held).w h)

theorem measured {q : ℕ} (live : 0 ≠ j.batch.held)
    (X Y : Fin j.batch.s → ℕ) (l l' : Fin I)
    (i i' : Fin q × (Fin a.t → ℕ))
    (v : First I V a.start) (w : First I ((play y a r).leave a h) (a.next h))
    (src : raw v.val = rawLive (axis j.batch) l.val (enters y r old).val i.1.val
      (a.split.join X i.2))
    (dst : raw w.val = rawLive (axis j.batch) l'.val (exits y a h r new).val i'.1.val
      (a.split.join Y i'.2)) :
    Measured a u (y j.batch.held).w h old new X Y b.pre.length
      (b.eyes v) ((b.advance a h r).eyes w) ∧
      (Same a u (y j.batch.held).w h old new l l' i i' ↔
        Stable a b.pre.length (axis j.batch) (b.eyes v) ((b.advance a h r).eyes w)) := by
  have pick : useSecond z e = axis j.batch :=
    Bool.eq_iff_iff.mpr ((second_iff r.stamp).trans (by unfold axis; simp))
  have data := eyes_stable b (b.advance a h r) a b.eq v w (b.record_other a h r)
    pick live (enters y r old) (exits y a h r new) l l' i.1.val i'.1.val _ _ src dst
  rw [a.split.last_join,a.split.last_join,← b.still_iff a h r old new] at data
  obtain ⟨mx,ux,dx⟩ := b.raw_at v b.eq pick live _ _ _ _ src
  obtain ⟨my,uy,dy⟩ := (b.advance a h r).raw_at w b.eq pick live _ _ _ _ dst
  rw [enter_record] at ux dx
  rw [exit_record] at uy dy
  refine ⟨⟨by rw [mx,a.split.first_join],by rw [my,a.split.first_join],
    fun i => congrFun ux _,fun i => congrFun uy _,?_,?_⟩,?_⟩
  · intro i
    rw [dx,form_digit,token_accept]
  · intro i
    rw [dy,form_digit,token_accept]
    have eq : returnDigits a h new.1.2.1 new.1.2.2 (a.position i) =
        (⟨Split.bits a.active h i,new.1.2.2 i⟩ : Glyph u) :=
      congrFun (a.split.first_join (fun i => (⟨Split.bits a.active h i,new.1.2.2 i⟩ : Glyph u))
        new.1.2.1) i
    rw [eq];rfl
  · refine Iff.trans ?_ data.symm
    exact and_congr eq_comm (and_congr Iff.rfl
      (eq_comm.trans (Prod.ext_iff.trans (and_congr Fin.ext_iff Iff.rfl))))

end Inside
end
end ThinMatmul.LiveCap.Inventory
