import Adaptive
import ChainRouteAfter
import LiveOpenWindow

/-! Every prefix of a window keeps a copy of its unused suffix.
The address embedding acts only on the past. -/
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


def splitDeck (eq : full = pre ++ es) : Deck s full ≃ Deck s pre × Deck s es :=
  (Equiv.cast (congrArg (Deck s) eq)).trans (peel s es pre)

theorem split_nil (d : Deck s full) :
    splitDeck (show full = [] ++ full from rfl) d = ((),d) := rfl

def extendDeck (e : Stamp) : (pre : List Stamp) → Deck s pre →
    (Fin s → (glyph e).Slot) → Deck s (pre++[e])
  | [],_,a => (a,())
  | _::ps,w,a => (w.1,extendDeck e ps w.2 a)

theorem shift_cut (eq : full = pre ++ e::es)
    (h : full = (pre++[e]) ++ es) (p : Deck s pre)
    (a : Fin s → (glyph e).Slot) (w : Deck s es) :
    (splitDeck eq).symm (p,a,w) = (splitDeck h).symm (extendDeck e pre p a,w) := by
  subst full
  induction pre with
  | nil => rfl
  | cons b pre ih =>
    let r : pre ++ e::es = pre ++ [e] ++ es := by simp
    have le := ih p.2 r
    change (p.1,(peel s (e::es) pre).symm (p.2,a,w)) = _
    have cast_cons {l l' : List Stamp} (he : l = l') (a : Fin s → (glyph b).Slot)
        (z : Deck s l') :
        (Equiv.cast (congrArg (Deck s) (congrArg (List.cons b) he))).symm (a,z) =
        (a,(Equiv.cast (congrArg (Deck s) he)).symm z) := by subst l; rfl
    rw [show (peel s (e::es) pre).symm (p.2,a,w) = _ from le]
    exact (cast_cons r p.1 ((peel s es (pre++[e])).symm (extendDeck e pre p.2 a,w))).symm

structure Inside (z : Adaptive) (x : Board s n k (full ++ ts) A)
    (es : List Stamp) (y : Board s n k (es ++ ts) V) where
  pre : List Stamp
  eq : full = pre ++ es
  pull : ∀ i, (y i).P × Deck s es ↪ (x i).P × Deck s full
  factor : ∀ i w, ∃ p a, ∀ d, pull i (w,d) = (p,(splitDeck eq).symm (a,d))

namespace Inside
variable {y : Board s n k (es ++ ts) V} (b : Inside z x es y)

def initial (z : Adaptive) (x : Board s n k (full ++ ts) A) :
    Inside z x full x where
  pre := []
  eq := rfl
  pull _ := Function.Embedding.refl _
  factor _ w := ⟨w,(),fun _ => rfl⟩

theorem same_tail (i : Fin 3) (w : (y i).P) (d : Deck s es) :
    (splitDeck b.eq (b.pull i (w,d)).2).2 = d := by
  obtain ⟨p,a,h⟩ := b.factor i w
  rw [h];simp

def unpack (i : Fin 3) : Fin (V i) ↪ Spare (x i) × Deck s full × Fields (y i).w where
  toFun a :=
    let p := shell (y i) a
    let q := b.pull i (p.1.1,p.2.1)
    ((q.1,p.1.2),q.2,p.2.2)
  inj' := by
    intro a c eq
    obtain ⟨ab,cd⟩ := Prod.mk.inj eq
    obtain ⟨ap,aq⟩ := Prod.mk.inj ab
    obtain ⟨bp,bq⟩ := Prod.mk.inj cd
    obtain ⟨p,q⟩ := Prod.mk.inj ((b.pull i).injective (Prod.ext ap bp))
    exact (shell (y i)).injective (Prod.ext (Prod.ext p aq) (Prod.ext q bq))

def back (I : ℕ) (G : Shapes s) :
    First I V G ↪ Waiting I x × Deck s full × Fields (y 1).w × Fields (y 2).w × Fields (Shape.x ∘ G) where
  toFun a :=
    let p := rawRows I V G a
    let w := b.unpack 2 p.2.1
    let u := b.unpack 1 p.2.2.1
    let D := weave z s full (w.2.1,u.2.1)
    ((p.1,w.1,u.1,D.2),D.1,u.2.2,w.2.2,p.2.2.2)
  inj' := by
    intro a c eq
    obtain ⟨ab,cd⟩ := Prod.mk.inj eq
    obtain ⟨i,ab⟩ := Prod.mk.inj ab
    obtain ⟨p,ab⟩ := Prod.mk.inj ab
    obtain ⟨q,w⟩ := Prod.mk.inj ab
    obtain ⟨d,cd⟩ := Prod.mk.inj cd
    obtain ⟨v,cd⟩ := Prod.mk.inj cd
    obtain ⟨u,r⟩ := Prod.mk.inj cd
    have same := (weave z s full).injective (Prod.ext d w)
    obtain ⟨e₂,e₁⟩ := Prod.mk.inj same
    apply (rawRows I V G).injective
    exact Prod.ext i (Prod.ext ((b.unpack 2).injective (Prod.ext p (Prod.ext e₂ u)))
      (Prod.ext ((b.unpack 1).injective (Prod.ext q (Prod.ext e₁ v))) r))

theorem back_initial (z : Adaptive) (x : Board s n k (full ++ ts) A)
    (a : First I A G) : (initial z x).back I G a = expose I G z x a := rfl

variable {y₀ : Board s n k ((e::es) ++ ts) V}
    (b₀ : Inside z x (e::es) y₀) (l : Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e u)

def advance : Inside z x es (Inventory.advance y₀ l h r) where
  pre := b₀.pre ++ [e]
  eq := b₀.eq.trans (List.append_assoc b₀.pre [e] es).symm
  pull i := {
    toFun := fun w =>
      let a := unwind y₀ l h r i w.1
      b₀.pull i (a.1,a.2,w.2)
    inj' := by
      intro a d he
      obtain ⟨p,q⟩ := Prod.mk.inj ((b₀.pull i).injective he)
      obtain ⟨q,t⟩ := Prod.mk.inj q
      exact Prod.ext ((unwind y₀ l h r i).injective (Prod.ext p q)) t }
  factor i w := by
    let q := unwind y₀ l h r i w
    obtain ⟨p,a,g⟩ := b₀.factor i q.1
    refine ⟨p,extendDeck e b₀.pre a q.2,fun d => ?_⟩
    exact (g (q.2,d)).trans (Prod.ext rfl (shift_cut ..))

theorem advance_pull (i : Fin 3) (w : (Inventory.advance y₀ l h r i).P) (d : Deck s es) :
    (b₀.advance l h r).pull i (w,d) =
      let q := unwind y₀ l h r i w
      b₀.pull i (q.1,q.2,d) := rfl

def revise (d : Deck s full) (a : Fin s → (glyph e).Slot) : Deck s full :=
  let q := splitDeck b₀.eq d
  (splitDeck b₀.eq).symm (q.1,a,q.2.2)

theorem revise_pull (i : Fin 3) (w : (y₀ i).P) (d : Deck s es)
    (a a' : Fin s → (glyph e).Slot) :
    b₀.revise (b₀.pull i (w,a,d)).2 a' = (b₀.pull i (w,a',d)).2 := by
  obtain ⟨p,r,g⟩ := b₀.factor i w
  erw [g (a,d),g (a',d)];simp [revise]

end Inside

end
end ThinMatmul.LiveCap.Inventory
