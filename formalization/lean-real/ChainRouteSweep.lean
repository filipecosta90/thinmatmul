import Adaptive
import ChainRouteRebuild
import LiveMapped

/-! One chronological window, or any prefix of it, through the
actual boards and the actual exchange policy. Recover the returned
copy digits in every completed frame and test their active classes. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Layout Dots)
open PackedBranch.Parallel (Method Split)
open IntegralAlgebra (K)
open PackedHistory (Rank Batch Policy History)
open ReaderPolicy (Branches)
open LiveChart (chooseDeck useSecond second_iff classes)
open Adaptive (cfg)
noncomputable section
variable {m n s k : ℕ} {hm : 0 < m} {j : Job} {V W : Dots}
    {z : Adaptive} {e : Stamp} {es rs ts : List Stamp} {u : Method (K hm) j}
    {bs : List Batch} {P : Policy ℕ bs} {v : History bs}

inductive Sweep (z : Adaptive) {s n k : ℕ} :
    {V : Dots} → {es : List Stamp} → Board s n k es V → List Stamp →
    {bs : List Batch} → Policy ℕ bs → History bs →
    {W : Dots} → {ts : List Stamp} → Board s n k ts W → Prop
  | nil {V : Dots} {es : List Stamp} (x : Board s n k es V) :
      Sweep z x [] (bs:=[]) () () x
  | cons {V W : Dots} {e : Stamp} {es rs ts : List Stamp} {j : Job}
      {m : ℕ} {hm : 0 < m} {u : Method (K hm) j}
      {bs : List Batch} (x : Board s n k (e::es) V)
      (l : Layout s j) (h : Rank j.batch) (r : Match (cfg n z) e u)
      (P : List ℕ → Policy ℕ bs) (v : History bs) {y : Board s n k ts W}
      (tail : Sweep z (advance x l h r) rs (P ((PackedLink.active l.active).exchange h)) v y) :
      Sweep z x (e::rs) (bs:=j.batch::bs) (PackedLink.active l.active,P) (h,v) y

structure Exposed (z : Adaptive) (x : Board s n k es V)
    (rs : List Stamp) {bs : List Batch} (P : Policy ℕ bs) (v : History bs)
    (y : Board s n k ts W) where
  pull : ∀ i, (y i).P ↪ (x i).P × Deck s rs
  good : ∀ (y₂ : (y 2).P) (y₁ : (y 1).P),
    Branches 0 (classes rs (chooseDeck z s rs (pull 2 y₂).2 (pull 1 y₁).2)) P v 0

private theorem past (A : Fin s → (glyph e).Slot) (y : Deck s rs)
    (ok : Branches 0 (classes rs y) P v 0) :
    Branches 0 (classes (e::rs) (A,y)) P v 1 := by
  apply (ReaderPolicy.branches_iff _ _ _ _ [] 1).mpr
  intro j f hit i read
  have h := (ReaderPolicy.branches_iff _ _ _ _ [] 0).mp ok j f hit i read
  rw [Nat.zero_add] at h
  rw [Nat.add_comm]
  exact h

variable (x : Board s n k (e::es) V) (l : Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e u)

theorem woven_held (y₂ : (advance x l h r 2).P) (y₁ : (advance x l h r 1).P)
    (ne : 0 ≠ j.batch.held) (i : Fin j.batch.s) :
    let p := (unwind x l h r 2 y₂).2
    let q := (unwind x l h r 1 y₁).2
    ((if useSecond z e then p else q) (l.position i)).1 = Split.bits l.active h i := by
  have same (a : Fin 3) (eq : a = j.batch.held) (y : (advance x l h r a).P) :
      ((unwind x l h r a y).2 (l.position i)).1 = Split.bits l.active h i := by
    subst a
    exact unwind_held x l h r y i
  split
  · rename_i eq
    exact same 2 ((second_iff r.stamp).mp eq).symm _
  · rename_i eq
    have h₂ := mt (second_iff r.stamp).mpr eq
    exact same 1 (by omega) _

private def peel (i : Fin 3) {Y : Type} (p : Y ↪ (advance x l h r i).P × Deck s rs) :
    Y ↪ (x i).P × Deck s (e::rs) where
  toFun y := let q := unwind x l h r i (p y).1; (q.1,q.2,(p y).2)
  inj' := by
    intro a b eq
    obtain ⟨first,last⟩ := Prod.mk.inj eq
    obtain ⟨second,tail⟩ := Prod.mk.inj last
    exact p.injective (Prod.ext ((unwind x l h r i).injective (Prod.ext first second)) tail)

def Exposed.cons (Q : List ℕ → Policy ℕ bs) (v : History bs) {y : Board s n k ts W}
    (t : Exposed z (advance x l h r) rs (Q ((PackedLink.active l.active).exchange h)) v y) :
    Exposed z x (e::rs) (bs:=j.batch::bs) (PackedLink.active l.active,Q) (h,v) y where
  pull i := peel x l h r i (t.pull i)
  good y₂ y₁ := by
    constructor
    · intro ne a mem
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mp
      conv_rhs => rw [PackedLink.exchange]
      rw [classes,dite_eq_left (l.position i).isLt]
      have h₁ := woven_held x l h r (t.pull 2 y₂).1 (t.pull 1 y₁).1 ne i
      have h₂ := marked l h i
      exact (Bool.eq_iff_iff.mp (h₁.trans h₂.symm)).trans (Iff.of_eq decide_eq_true_eq)
    · exact past _ _ (t.good y₂ y₁)

theorem Sweep.expose {x : Board s n k es V} {y : Board s n k ts W}
    (h : Sweep z x rs P v y) : Nonempty (Exposed z x rs P v y) := by
  induction h with
  | nil x => exact ⟨⟨fun _ => ⟨fun t => (t,()),fun _ _ e => (Prod.mk.inj e).1⟩,
      fun _ _ => trivial⟩⟩
  | cons x l h r P v _ ih => exact ⟨Exposed.cons x l h r P v ih.some⟩

end
end ThinMatmul.LiveCap.Inventory
