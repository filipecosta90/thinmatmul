import Adaptive
import LiveInput

/-! At each boundary pin all live rows to one chart. Complete local
fibres let us cancel their cardinality, so no separate estimate for
the number of outside labels is needed. -/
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

variable {A B X : Type} {r : ℕ}

theorem cancel_fibre [Fintype A] [Fintype B] [Nonempty B]
    (g : A × B ↪ (X × Fin r) × B) (l : A → X) (eq : ∀ a b, (g (a,b)).1.1 = l a) :
    ∃ h : A ↪ X × Fin r, ∀ a, (h a).1 = l a := by
  have one (x : X) : Nonempty ({a // l a = x} ↪ Fin r) := by
    let f : {a // l a = x} × B → Fin r × B := fun t =>
      ((g (t.1.val,t.2)).1.2,(g (t.1.val,t.2)).2)
    have inj : Function.Injective f := by
      rintro ⟨a,b⟩ ⟨c,d⟩ hv
      have he : (a.val,b) = (c.val,d) := g.injective (Prod.ext
        (Prod.ext (by rw [eq,eq,a.property,c.property]) (congrArg Prod.fst hv))
          (congrArg (@Prod.snd (Fin r) B) hv))
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (@Prod.snd A B) he)
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_prod,Fintype.card_prod] at le
    exact Function.Embedding.nonempty_of_card_le
      (Nat.le_of_mul_le_mul_right le Fintype.card_pos)
  let e := fun x => (one x).some
  let h : A → X × Fin r := fun a => (l a,e (l a) ⟨a,rfl⟩)
  refine ⟨⟨h,?_⟩,fun _ => rfl⟩
  intro a b same
  have s := congrArg Prod.fst same
  have k : e (l a) ⟨a,rfl⟩ = e (l b) ⟨b,rfl⟩ := congrArg Prod.snd same
  have shift (a : A) (x : X) (v : l a = x) : e (l a) ⟨a,rfl⟩ = e x ⟨a,v⟩ := by
    subst x; rfl
  exact congrArg Subtype.val ((e (l b)).injective ((shift a (l b) s).symm.trans k))

def enumerate (A : Type) [Fintype A] : Schedule A :=
  ⟨Finset.univ.toList,fun a => by simp⟩

namespace Cut
variable (t : Cut u F ls) {f : Layout u I F}

theorem inhabited : Nonempty t.Local := by
  let b := BlockVariance.tuples (bundle (D u ls) t.ps)
  have e : 0 < cells t.ps := by
    rw [t.cell_count]
    exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by have := u.hn; omega)))
      (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact ⟨(box _ _).symm (b.entries.get ⟨0,LiveCap.tuple_pos _⟩,⟨0,e⟩)⟩

structure Boundary (f : Layout u I F) (A : Type) where
  put : A × t.Local ↪ First I u.kept F
  outside : A → Tuple t.rest
  word : ∀ a b, (f.symm (put (a,b))).1 = t.join (outside a,(box (D u ls) t.ps b).1)

structure Assignment (B : t.Boundary f A) where
  axis : t.Axis f
  order : axis.pair = t.join
  addr : A ↪ t.Other I
  label : ∀ a, (addr a).1 = B.outside a
  entry : ∀ a b, axis.chart.run (addr a,b) = B.put (a,b)

theorem assign (B : t.Boundary f A) : Nonempty (t.Assignment B) := by
  let l := BlockVariance.tuples (bundle (D u ls) t.ps)
  let : Fintype t.SmallWord := Fintype.ofList l.entries l.covers
  let : Fintype t.Local := Fintype.ofEquiv _ (box (D u ls) t.ps).symm
  let : Nonempty t.Local := t.inhabited
  let : Fintype (Tuple t.rest) :=
    Fintype.ofList (BlockVariance.tuples _).entries (BlockVariance.tuples _).covers
  let e := prepare (D u ls) t.ps t.join (t.exact_size I) f
  let g := B.put.trans e.symm.toEmbedding
  let : Fintype (A × t.Local) := Fintype.ofInjective _ g.injective
  let : Fintype A := Fintype.ofInjective (fun x : A => (x,t.inhabited.some))
    (fun _ _ eq => congrArg Prod.fst eq)
  have h (a : A) (b : t.Local) : (g (a,b)).1.1 = B.outside a := by
    have c := prepare_label (D u ls) t.ps t.join (t.exact_size I) f
      (g (a,b)).1 (g (a,b)).2
    rw [Prod.mk.eta,show prepare (D u ls) t.ps t.join (t.exact_size I) f (g (a,b)) =
      B.put (a,b) from e.apply_symm_apply _,B.word] at c
    exact congrArg Prod.fst (t.join.injective c.symm)
  obtain ⟨addr,ha⟩ := cancel_fibre g B.outside h
  let p : A × t.Local ↪ t.Other I × t.Local :=
    ⟨fun x => (addr x.1,x.2),fun _ _ eq => Prod.ext (addr.injective (congrArg Prod.fst eq))
      (congrArg (@Prod.snd (t.Other I) t.Local) eq)⟩
  obtain ⟨a,k,v⟩ := t.aligned f (enumerate _) p B.put (fun ⟨x,y⟩ => by
    rw [B.word]
    exact congrArg (fun z => t.join (z,(box (D u ls) t.ps y).1)) (ha x).symm)
  exact ⟨a,k,addr,ha,fun x y => v (x,y)⟩

end Cut
end
end ThinMatmul.LiveChart
