import Adaptive
import RouteShelf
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

abbrev omitted (a : Layout s j) (i : Fin s) : Prop :=
  ∃ l : Fin a.t, i = a.split.pos (.inr l)

def Tracks (a : Layout s j) (t : ℕ) {i : Fin 3} (d e : Register x i) :=
  d.1 = e.1 ∧ Keeps (omitted a) t d.2.1 e.2.1 ∧
  ∀ l, d.2.2 (a.split.pos (.inr l)) = e.2.2 (a.split.pos (.inr l))

namespace Inside
variable (b : Inside z x (e::es) y) (a : Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e u)

theorem form_digit (i : Fin 3) (w : Temp y i) (c : Fin s → (glyph e).Slot)
    (M : Fin s → ℕ) (t : Fin s) :
    (deckRow _ (b.form i w c M).2.1 t)[b.pre.length]? = some (token (c t)) := by
  let q := peel s ts es w.2.1
  obtain ⟨p,f,eq⟩ := b.factor i w.1
  change (deckRow _ (b.pull i (w.1,c,q.1)).2 t)[b.pre.length]? = _
  erw [eq]
  exact split_at b.eq _ _ _ _

theorem form_tracks (i : Fin 3) (v w : Temp y i) (c d : Fin s → (glyph e).Slot)
    (M N : Fin s → ℕ) :
    Tracks a b.pre.length (b.form i v c M) (b.form i w d N) ↔ v = w ∧
      (∀ l, c (a.split.pos (.inr l)) = d (a.split.pos (.inr l))) ∧
      (∀ l, M (a.split.pos (.inr l)) = N (a.split.pos (.inr l))) := by
  obtain ⟨p,f,eq⟩ := b.factor i v.1
  obtain ⟨p',f',eq'⟩ := b.factor i w.1
  unfold Tracks form
  dsimp only
  erw [eq,eq']
  simp only [Prod.mk.injEq,keeps_iff]
  constructor
  · rintro ⟨⟨pp,q,z⟩,⟨ff,same,t⟩,last⟩
    have joint := (b.pull i).injective ((eq (c,(peel s ts es v.2.1).1)).trans
      ((congrArg₂ Prod.mk pp (congrArg (splitDeck b.eq (s:=s)).symm
        (congrArg₂ Prod.mk ff rfl))).trans (eq' _).symm))
    refine ⟨Prod.ext (Prod.mk.inj joint).1
      (Prod.ext ((peel s ts es).injective (Prod.ext t q)) z),fun l => same _ ⟨l,rfl⟩,last⟩
  · rintro ⟨rfl,same,last⟩
    obtain ⟨p',ff⟩ := Prod.mk.inj ((eq (c,(peel s ts es v.2.1).1)).symm.trans (eq' _))
    exact ⟨⟨p',rfl,rfl⟩,⟨(Prod.mk.inj ((splitDeck b.eq).symm.injective ff)).1,
      fun i ⟨l,h⟩ => h.symm ▸ same l,rfl⟩,last⟩

theorem token_accept (v : Fin s → Glyph u) (i : Fin s) :
    token (accept r v i) = token (v i) := by
  have aux {a b : Bool} {m n : ℕ} (x : ReaderSwap.Digit b n)
      (gg : ReaderSwap.Digit a m = ReaderSwap.Digit b n)
      (eq : a = b) (num : m = n) : token ((Equiv.cast gg).symm x) = token x := by
    subst a m; rfl
  have eq : (glyph e).n = u.n := by
    have pos := r.stamp.valid.1
    rw [r.parameter]; unfold glyph BlockVariance.Move.n; dsimp; omega
  exact aux (v i) (width_stamp r.stamp r.second r.parameter) r.second.symm eq

variable (old : Input (Temp y j.batch.held) u (y j.batch.held).w)
    (new : Output (Temp y j.batch.held) a u (y j.batch.held).w h)

theorem still_iff :
    still a u _ h old new ↔
    Tracks a b.pre.length (b.record j.batch.held (enters y r old))
      ((b.advance a h r).record j.batch.held (exits y a h r new)) := by
  rw [enter_record,exit_record,form_tracks]
  constructor
  · intro h
    obtain ⟨p,q⟩ := Prod.mk.inj h
    refine ⟨p.symm,fun i => ?_,fun i => congrArg Fin.val (Prod.mk.inj (congrFun q i)).2.symm⟩
    apply congrArg (point r.stamp r.second r.parameter).symm
    rw [show returnDigits a _ _ _ (a.split.pos (.inr i)) = _ from
      congrFun (a.split.last_join _ _) i]
    exact (Prod.mk.inj (congrFun q i)).1.symm
  · rintro ⟨p,q,t⟩
    refine Prod.ext p.symm (funext fun i => Prod.ext ?_ (Fin.ext (t i).symm))
    have e := (point r.stamp r.second r.parameter).symm.injective (q i)
    exact (congrFun (a.split.last_join _ _) i).symm.trans e.symm

theorem record_other (i : Fin 3) (ne : i ≠ j.batch.held)
    (v : Fin (V i)) (w : Fin ((play y a r).leave a h i)) :
    b.record i v = (b.advance a h r).record i w ↔ v.val = w.val := by
  have back (v : Fin (V i)) (eq : v.val = w.val) :
      b.record i v = (b.advance a h r).record i w := by
    obtain ⟨p,q,g⟩ := b.unpack_other a h r i ne v w eq
    exact Prod.ext p (Prod.ext q (funext g))
  refine ⟨fun same => ?_,back v⟩
  have sz : (play y a r).leave a h i = V i := by
    simp [PackedBranch.Parallel.Frame.leave,PackedBranch.place,ne]
  have g := same.trans (back (Fin.cast sz w) rfl).symm
  exact congrArg Fin.val ((b.unpack i).injective (Prod.ext (Prod.mk.inj g).1
    (Prod.ext (Prod.mk.inj (Prod.mk.inj g).2).1 (funext fun j =>
      Fin.ext (congrFun (Prod.mk.inj (Prod.mk.inj g).2).2 j)))))

end Inside
end
end ThinMatmul.LiveCap.Inventory
