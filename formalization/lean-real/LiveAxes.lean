import Adaptive
import LiveNames

/-! A root has one copy digit and one shared index. The split takes
exactly the digits of the active positions, in their layout order.
The remaining positions, together with every later axis, form Q. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}

abbrev Fields {s : ℕ} (w : Fin s → ℕ) := ∀ i, Fin (w i)
abbrev Glyph (u : Method (K hm) j) := Digit u.second u.n

variable (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)

def active := a.split.first w
def idle := a.split.last w

abbrev Input (P : Type) (u : Method (K hm) j) (w : Fin s → ℕ) :=
  P × (Fin s → Glyph u) × Fields w

abbrev Passive (P : Type) (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ) :=
  P × ((i : Fin a.t) → Glyph u × Fin (idle a w i))

abbrev Use (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ) :=
  (i : Fin j.batch.s) → Glyph u × Fin (active a w i)

def Q (b : ℕ) := b*(List.ofFn (fun i => capacity u.second u.n (idle a w i))).prod

def passive (p : P ≃ Fin b) :
    Passive P a u w ≃ Fin (Q a u w b) :=
  pair p (tuple a.t (fun i => live u (idle a w i)))

def take : Use a u w ≃ Fin (u.cost (active a w)) :=
  tuple j.batch.s (fun i => live u (active a w i))

def side {A B C : Type} : A × B × C ≃ (A × C) × B where
  toFun t := ((t.1,t.2.2),t.2.1)
  invFun t := (t.1.1,t.2,t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def prepare (P : Type) (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ) :
    Input P u w ≃ Passive P a u w × Use a u w :=
  (Equiv.prodCongr (Equiv.refl P)
    ((distribute (fun _ => Glyph u) (fun i => Fin (w i))).symm.trans
      (detach a.split (fun i => Glyph u × Fin (w i))))).trans side

def enter (p : P ≃ Fin b) : Input P u w ≃ Fin (Q a u w b * u.cost (active a w)) :=
  (prepare P a u w).trans (pair (passive a u w p) (take a u w))

theorem enter_tag (p : P ≃ Fin b) (r : P) (d : Fin s → Glyph u) (x : Fields w) :
    enter a u w p (r,d,x) =
      Copies.combine
        (passive a u w p (r,fun i => (d (a.split.pos (.inr i)),x (a.split.pos (.inr i)))))
        (take a u w (fun i => (d (a.position i),x (a.position i)))) := rfl

variable (h : Rank j.batch)

def newWidths (i : Fin j.batch.s) :=
  ReaderSwap.next u.second (Split.bits a.active h i) u.n
    (rounded u.second u.n (active a w i))

def exitWidths (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ) (h : Rank j.batch) :=
  a.split.join (newWidths a u w h) (idle a w)

theorem active_eq (i : Fin j.batch.s) :
    exitWidths a u w h (a.position i) =
      ReaderSwap.next u.second (Split.bits a.active h i) u.n
        (rounded u.second u.n (w (a.position i))) :=
  congrFun (a.split.first_join (newWidths a u w h) (idle a w)) i

theorem passive_eq (i : Fin a.t) :
    exitWidths a u w h (a.split.pos (.inr i)) = w (a.split.pos (.inr i)) :=
  congrFun (a.split.last_join (newWidths a u w h) (idle a w)) i

abbrev Class (a : Layout s j) (u : Method (K hm) j) (h : Rank j.batch) :=
  ∀ i, Fin (width u.second (Split.bits a.active h i) u.n)

abbrev Returned (P : Type) (a : Layout s j) (u : Method (K hm) j) (h : Rank j.batch) :=
  P × (Fin a.t → Glyph u) × Class a u h

abbrev Output (P : Type) (a : Layout s j) (u : Method (K hm) j)
    (w : Fin s → ℕ) (h : Rank j.batch) :=
  Returned P a u h × Fields (exitWidths a u w h)

abbrev Result (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ) (h : Rank j.batch) :=
  (i : Fin j.batch.s) → Mark u.second (Split.bits a.active h i) u.n
    (rounded u.second u.n (active a w i))

def give : Result a u w h ≃ Fin (u.give a (active a w) h) :=
  tuple j.batch.s (fun i => spent u (Split.bits a.active h i) (active a w i))

def divide :
    Fields (exitWidths a u w h) ≃ Fields (newWidths a u w h) × Fields (idle a w) :=
  (detach a.split (fun i => Fin (exitWidths a u w h i))).trans
    (Equiv.prodCongr (Equiv.piCongrRight (fun i => finCongr (active_eq a u w h i)))
      (Equiv.piCongrRight (fun i => finCongr (passive_eq a u w h i))))

def arrange {A B C D E : Type} :
    (A × B × C) × D × E ≃ (A × B × E) × C × D where
  toFun x := ((x.1.1,x.1.2.1,x.2.2),x.1.2.2,x.2.1)
  invFun x := ((x.1.1,x.1.2.1,x.2.1),x.2.2,x.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def release (P : Type) (a : Layout s j) (u : Method (K hm) j)
    (w : Fin s → ℕ) (h : Rank j.batch) :
    Output P a u w h ≃ Passive P a u w × Result a u w h :=
  ((Equiv.prodCongr (Equiv.refl _) (divide a u w h)).trans arrange).trans
    (Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl P)
        (distribute (fun _ => Glyph u) (fun i => Fin (idle a w i))).symm)
      (distribute (fun i => Fin (width u.second (Split.bits a.active h i) u.n))
        (fun i => Fin (newWidths a u w h i))).symm)

def leave (p : P ≃ Fin b) : Output P a u w h ≃ Fin (Q a u w b * u.give a (active a w) h) :=
  (release P a u w h).trans (pair (passive a u w p) (give a u w h))

theorem leave_tag (p : P ≃ Fin b) (r : P) (d : Fin a.t → Glyph u)
    (y : Class a u h) (x : Fields (exitWidths a u w h)) :
    leave a u w h p ((r,d,y),x) =
      Copies.combine (passive a u w p (r,fun i => (d i,(divide a u w h x).2 i)))
        (give a u w h (fun i => (y i,(divide a u w h x).1 i))) := rfl

end
end ThinMatmul.LiveCap.Inventory
