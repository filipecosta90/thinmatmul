import Adaptive
import ChainRouteExit

/-! Unpack the two final dot axes. Recover both full decks, then
pair the read deck with the two returned shared axes. The complement
is precisely the passive space of the incoming chart. -/
namespace ThinMatmul.LiveCap.Inventory.Exposed
open PackedBranch (Job Dots Shapes)
open LiveChart (First weave chooseDeck classes)
open ReaderPolicy (Branches)
open PackedHistory (Batch Policy History)
noncomputable section
variable {n s k : ℕ} {A W : Dots} {G : Shapes s}
    {z : Adaptive} {rs ts : List Stamp}
    {bs : List Batch} {P : Policy ℕ bs} {v : History bs}
    {x : Board s n k (rs ++ ts) A} {y : Board s n k ts W}
    (e : Exposed z x rs P v y)

def unpack (i : Fin 3) : Fin (W i) ↪ Spare (x i) × Deck s rs × Fields (y i).w where
  toFun a :=
    let p := (y i).addr.symm a
    let q := e.pull i p.1
    ((q.1,p.2.1),q.2,p.2.2)
  inj' := by
    intro a b eq
    obtain ⟨ab,cd⟩ := Prod.mk.inj eq
    obtain ⟨ap,aq⟩ := Prod.mk.inj ab
    obtain ⟨bp,bq⟩ := Prod.mk.inj cd
    exact (y i).addr.symm.injective (Prod.ext ((e.pull i).injective (Prod.ext ap bp)) (Prod.ext aq bq))

def back (I : ℕ) (G : Shapes s) :
    First I W G ↪ Waiting I x × Deck s rs × Fields (y 1).w × Fields (y 2).w × Fields (MultiState.Shape.x ∘ G) where
  toFun a :=
    let p := rawRows I W G a
    let w := e.unpack 2 p.2.1
    let u := e.unpack 1 p.2.2.1
    let D := weave z s rs (w.2.1,u.2.1)
    ((p.1,w.1,u.1,D.2),D.1,u.2.2,w.2.2,p.2.2.2)
  inj' := by
    intro a b eq
    obtain ⟨ab,cd⟩ := Prod.mk.inj eq
    obtain ⟨i,ab⟩ := Prod.mk.inj ab
    obtain ⟨p,ab⟩ := Prod.mk.inj ab
    obtain ⟨q,w⟩ := Prod.mk.inj ab
    obtain ⟨d,cd⟩ := Prod.mk.inj cd
    obtain ⟨v,cd⟩ := Prod.mk.inj cd
    obtain ⟨u,r⟩ := Prod.mk.inj cd
    have same := (weave z s rs).injective (Prod.ext d w)
    obtain ⟨e₂,e₁⟩ := Prod.mk.inj same
    apply (rawRows I W G).injective
    exact Prod.ext i (Prod.ext ((e.unpack 2).injective (Prod.ext p (Prod.ext e₂ u)))
      (Prod.ext ((e.unpack 1).injective (Prod.ext q (Prod.ext e₁ v))) r))

theorem back_passive {I : ℕ} (a : First I W G) :
    let w := e.unpack 2 a.val.2.1
    let u := e.unpack 1 a.val.2.2.1
    (e.back I G a).1 = (a.val.1,w.1,u.1,chooseDeck z s rs u.2.1 w.2.1) := rfl

theorem back_good {I : ℕ} (a : First I W G) :
    Branches 0 (classes rs (e.back I G a).2.1) P v 0 :=
  e.good ((y 2).addr.symm a.val.2.1).1 ((y 1).addr.symm a.val.2.2.1).1

end
end ThinMatmul.LiveCap.Inventory.Exposed
