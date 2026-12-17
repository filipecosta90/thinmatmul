import Adaptive
import LiveOpening

/-! Separate future addresses from previously returned labels. A
split consumes one digit for each active root. The unused digits,
the shared widths of untouched roots and all later digits have the
same addresses on both sides. -/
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
variable {T U : Type} {w : Fin s → ℕ}

abbrev Bank (P T : Type) (w : Fin s → ℕ) (v : ℕ) :=
  P × T × Fields w ≃ Fin v

def shiftAxes {A B C D : Type} :
    (A × B) × C × D ≃ A × (C × B) × D where
  toFun t := (t.1.1,(t.2.1,t.1.2),t.2.2)
  invFun t := ((t.1,t.2.1.2),t.2.1.1,t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def shiftResult {A B C D : Type} :
    (A × C) × B × D ≃ ((A × B) × C) × D where
  toFun t := (((t.1.1,t.2.1),t.1.2),t.2.2)
  invFun t := ((t.1.1.1,t.1.2),t.1.1.2,t.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
  (p : P ≃ Fin b) (t' : T ≃ Fin c) (E : Bank P U w (V j.batch.held))
  (slot : U ≃ (Fin s → Glyph u) × T)

def opening (u : Method (K hm) j) (w : Fin s → ℕ)
    (E : Bank P U w (V j.batch.held)) (slot : U ≃ (Fin s → Glyph u) × T) :
    Input (P × T) u w ≃ Fin (V j.batch.held) :=
  (shiftAxes.trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr slot.symm (Equiv.refl _)))).trans E

def step := frame a u w (pair p t') (opening u w E slot)

theorem step_number (r : P) (y : T) (d : Fin s → Glyph u) (x : Fields w) :
    let f := step a u w p t' E slot
    f.openAt.send j.batch.held (Fin.cast f.entry_eq.symm
      (Copies.combine
        (passive a u w (pair p t') ((r,y),fun i =>
          (d (a.split.pos (.inr i)),x (a.split.pos (.inr i)))))
        (take a u w (fun i => (d (a.position i),x (a.position i)))))) =
      E (r,slot.symm (d,y),x) :=
  frame_tag a u w (pair p t') (opening u w E slot) (r,y) d x

theorem step_pays (hn : 513 ≤ n) (few : s ≤ 2*n^5) (small : j.p+1 ≤ n^2)
    (low : ∀ i, n^91 ≤ w i) (h : Rank j.batch) :
    Pays n j V ((step a u w p t' E slot).leave a h) :=
  funded a u w _ _ hn few small low h

theorem step_exact : (step a u w p t' E slot).Q * u.cost (active a w) = V j.batch.held :=
  full a u w (pair p t') (opening u w E slot)

def carry (h : Rank j.batch) : Bank (Returned P a u h) T (exitWidths a u w h)
    ((step a u w p t' E slot).leave a h j.batch.held) :=
  shiftResult.trans (result a u w (pair p t') (opening u w E slot) h)

theorem carry_number (h : Rank j.batch) (r : P) (y : T) (d : Fin a.t → Glyph u)
    (z : Class a u h) (x : Fields (exitWidths a u w h)) :
    (carry a u w p t' E slot h ((r,d,z),y,x)).val =
      (Copies.combine (passive a u w (pair p t') ((r,y),fun i => (d i,(divide a u w h x).2 i)))
        (give a u w h (fun i => (z i,(divide a u w h x).1 i)))).val := rfl

theorem leave_same (h : Rank j.batch) (i : Fin 3) (ne : i ≠ j.batch.held) :
    (step a u w p t' E slot).leave a h i = V i := by
  simp [Frame.leave,PackedBranch.place,ne]

def unchanged (h : Rank j.batch) {i : Fin 3} (ne : i ≠ j.batch.held)
    {A B : Type} {v : Fin s → ℕ} (D : Bank A B v (V i)) :
    Bank A B v ((step a u w p t' E slot).leave a h i) :=
  D.trans (finCongr (leave_same a u w p t' E slot h i ne).symm)

theorem unchanged_number (h : Rank j.batch) {i : Fin 3} (ne : i ≠ j.batch.held)
    {A B : Type} {v : Fin s → ℕ} (D : Bank A B v (V i)) (x) :
    (unchanged a u w p t' E slot h ne D x).val = (D x).val := rfl

def refresh {w v : Fin s → ℕ} (E : Bank P U w b) (slot : U ≃ Fields v × T) :
    Bank (P × Fields w) T v b :=
  let shift : (P × Fields w) × T × Fields v ≃ P × U × Fields w :=
    { toFun x := (x.1.1,slot.symm (x.2.2,x.2.1),x.1.2)
      invFun x := ((x.1,x.2.2),(slot x.2.1).2,(slot x.2.1).1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  shift.trans E

theorem refresh_number {w v : Fin s → ℕ} (E : Bank P U w b) (slot : U ≃ Fields v × T)
    (r : P) (x : Fields w) (y : T) (z : Fields v) :
    refresh E slot ((r,x),y,z) = E (r,slot.symm (z,y),x) := rfl

end
end ThinMatmul.LiveCap.Inventory
