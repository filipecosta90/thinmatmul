import Adaptive
import LiveUnwind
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

open LiveChart (deckFlag useSecond second_iff)
namespace Inside

theorem split_pick (z : Adaptive) (eq : full = pre ++ es) (a d : Deck s full) :
    (splitDeck eq (chooseDeck z s full a d)).2 =
      chooseDeck z s es (splitDeck eq a).2 (splitDeck eq d).2 := by
  subst full
  induction pre with
  | nil => rfl
  | cons e pre ih => exact ih a.2 d.2

theorem flag_head (eq : full = pre ++ e::es) (a : Deck s full) (i : Fin s) :
    classes full a pre.length i.val = (((splitDeck eq a).2).1 i).1 := by
  rw [classes,dite_eq_left i.isLt]
  subst full
  induction pre with
  | nil => rfl
  | cons e pre ih => exact ih a.2

def Hit {y : Board s n k (es ++ ts) V} (b : Inside z x es y)
    (i : Fin 3) (p : (x i).P) (d : Deck s full) :=
  ∃ w, b.pull i w = (p,d)

def Reach {y : Board s n k (es ++ ts) V} (b : Inside z x es y) (P : Waiting I x)
    (d : Deck s full) :=
  b.Hit 2 P.2.1.1 (chooseDeck z s full d P.2.2.2) ∧
  b.Hit 1 P.2.2.1.1 (chooseDeck z s full P.2.2.2 d)

variable {y : Board s n k ((e::es) ++ ts) V}
    (b : Inside z x (e::es) y) (l : Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e u)

theorem hit_advance (i : Fin 3) (p : (x i).P) (d : Deck s full) :
    (b.advance l h r).Hit i p d ↔ b.Hit i p d ∧
      (i = j.batch.held → ∀ t, (((splitDeck b.eq d).2).1 (l.position t)).1 =
          Split.bits l.active h t) := by
  constructor
  · rintro ⟨⟨w,a⟩,eq⟩
    let q := unwind y l h r i w
    have g : b.pull i (q.1,q.2,a) = (p,d) := eq
    refine ⟨⟨_,g⟩,?_⟩
    intro he t
    have same := b.same_tail i q.1 (q.2,a)
    erw [g] at same
    change (((splitDeck b.eq d).2).1 (l.position t)).1 = _
    rw [show (splitDeck b.eq d).2 = _ from same]
    subst i
    exact unwind_held y l h r w t
  · rintro ⟨⟨⟨w,c⟩,g⟩,hit⟩
    have eq := b.same_tail i w c
    rw [g] at eq
    change (splitDeck b.eq d).2 = c at eq
    rw [eq] at hit
    obtain ⟨t,et⟩ := unwind_full l h r i w c.1 hit
    refine ⟨(t,c.2),?_⟩
    rw [advance_pull]
    dsimp only
    rw [et]
    exact g

theorem reach_advance (P : Waiting I x) (d : Deck s full) :
    (b.advance l h r).Reach P d ↔ b.Reach P d ∧
      (0 ≠ j.batch.held → ∀ t, classes full d b.pre.length (l.position t).val =
          Split.bits l.active h t) := by
  rw [Reach,hit_advance,hit_advance,Reach,split_pick,split_pick]
  simp only [flag_head b.eq d,chooseDeck]
  by_cases ne : j.batch.held = 2
  · simp [ne,show useSecond z e = true from (second_iff r.stamp).mpr ne,and_assoc,and_comm]
  have alt := mt (second_iff r.stamp).mp ne
  by_cases he : j.batch.held = 1
  · simp [he,alt,and_assoc]
  have zero : j.batch.held = 0 := by omega
  simp [zero]
end Inside
end
end ThinMatmul.LiveCap.Inventory
