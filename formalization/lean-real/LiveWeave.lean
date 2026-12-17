import Adaptive
import LiveBook
import LiveDeck

/-! At a given time only one of the two copy digits is graded. Swap
the two sources according to the public held axis. Within a window
transpose the resulting time-by-root rectangle. -/
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

open Cut
open PackedHistory (Batch Rank Policy execute numbers empty)
open ThinMatmul.Dyadic (Pair level)
open RunClock (Counts State)
open ClockPlan (finish)
open Adaptive (cfg)
open ReaderPolicy.DyadicBlock (itinerary)
open BlockVariance (parts)
open Population (ell)
variable {z : Adaptive} {c : Counts} {a : RunClock.Config} {l : List Batch}
  {ps : List (Piece u F)} {p : Piece u F} {o : Cut.Order u F}
open LiveCap (Stamp steps)
open LiveCap.Inventory (Deck glyph stamps)
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
variable {es ts : List Stamp} {ls : List ℕ} {e : Stamp}


def useSecond (z : Adaptive) (e : Stamp) : Bool :=
  if e.2.2 then !e.2.1 && z e.1 else !z e.1

theorem second_iff {j : Job} (h : LiveCap.Fits (cfg n z) e j) :
    useSecond z e = true ↔ j.batch.held = 2 := by
  rw [h.held]
  have aux (x y b : Bool) : (if x then !y && b else !b) = true ↔
      (if x then if y then 0 else if b then 2 else 1 else if b then 1 else 2 : Fin 3) = 2 := by
    cases x <;> cases y <;> cases b <;> decide
  exact aux e.2.2 e.2.1 (z e.1)

def chooseDeck (z : Adaptive) (s : ℕ) :
    (es : List Stamp) → Deck s es → Deck s es → Deck s es
  | [],_,_ => ()
  | e::es,x,y => (if useSecond z e then x.1 else y.1,chooseDeck z s es x.2 y.2)

theorem choose_twice (z : Adaptive) (s : ℕ) (es : List Stamp) (x y : Deck s es) :
    chooseDeck z s es (chooseDeck z s es x y) (chooseDeck z s es y x) = x := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [chooseDeck,ih]
    split <;> rfl

def weave (z : Adaptive) (s : ℕ) (es : List Stamp) :
    Deck s es × Deck s es ≃ Deck s es × Deck s es where
  toFun t := (chooseDeck z s es t.1 t.2,chooseDeck z s es t.2 t.1)
  invFun t := (chooseDeck z s es t.1 t.2,chooseDeck z s es t.2 t.1)
  left_inv _ := Prod.ext (choose_twice ..) (choose_twice ..)
  right_inv _ := Prod.ext (choose_twice ..) (choose_twice ..)

def pack (s : ℕ) : (es : List Stamp) → Deck s es ≃ (Fin s → Tuple (es.map glyph))
  | [] => ⟨fun _ _ => (),fun _ => (),fun _ => rfl,fun _ => rfl⟩
  | e::es =>
    { toFun := fun v i => (v.1 i,pack s es v.2 i)
      invFun := fun f => (fun i => (f i).1,(pack s es).symm (fun i => (f i).2))
      left_inv := fun v => Prod.ext rfl ((pack s es).symm_apply_apply v.2)
      right_inv := fun f => by
        funext i
        exact Prod.ext rfl (congrFun ((pack s es).apply_symm_apply (fun i => (f i).2)) i) }

def rowsOf (D : Digits n m) : (ps : List (ReaderResidue.Shape n)) →
    (Fin ps.length → Tuple D.moves) ≃ Tuple (bundle D ps)
  | [] => ⟨fun _ => (),fun _ i => Fin.elim0 i,fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩
  | _::ps =>
    let g : (Fin (ps.length+1) → Tuple D.moves) ≃
        Tuple D.moves × (Fin ps.length → Tuple D.moves) :=
      ⟨fun f => (f 0,fun i => f i.succ),fun x => Fin.cases x.1 x.2,
        fun f => funext fun i => by cases i using Fin.cases <;> simp,fun x => by simp⟩
    (g.trans ((Equiv.refl _).prodCongr (rowsOf D ps))).trans (combine ..)

theorem ordered_digits (u : Site n d s jobs V) (ls : List ℕ) :
    (stamps n ls).map glyph = (D u ls).moves := by
  unfold D
  rw [DyadicBlock.Dual.chronological,DyadicBlock.Dual.perRoot,ReaderPolicy.DyadicBlock.perRoot,stamps,
    List.map_flatMap,List.flatMap_assoc]
  rfl

def grid (p : Piece u F) : Deck s (stamps n p.1) ≃ p.2.SmallWord :=
  (pack s _).trans ((Equiv.arrowCongr (finCongr p.2.length.symm)
    (castOrder (ordered_digits u p.1)).e).trans (rowsOf (D u p.1) p.2.ps))

end
end ThinMatmul.LiveChart
