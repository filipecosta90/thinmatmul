import Adaptive
import LiveCharge

/-! For each individual root, X shortens by the stride if and only
if the scheduled move would grow the ideal shared width. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
variable {k : ℕ} {e : Stamp} {es : List Stamp}
  {a : RunClock.Config} {u : Method (K hm) j}
open ReaderPolicy (TwoMoves choice ideal)
open PackedHistory (History Policy Batch execute Active)
open ClockPlan (parentAt childAt face)
open MultiState (Shape)

def debit (e : Stamp) (b : Option Bool) :=
  if e.2.1 then if b = none then 0 else e.1.h
  else if b = some false then e.1.h else 0

private theorem shape_change (f : Fits a e j) (b : Bool) :
    let c := if j.batch.held = 0 then none else some b
    (parentAt j).x =
      (childAt j (if b then 3 else 0)).x + debit e c := by
  obtain ⟨p,r,t⟩ := e
  have eq := j.size
  rw [← f.count] at eq
  have h := f.width
  have stride := f.stride
  change j.r = p.h at stride
  have held := f.held
  have sw := f.turn
  cases r <;> cases t <;>
    simp only [ReaderSwap.p,ReaderSwap.a1,Bool.false_eq_true,↓reduceIte,
      Nat.add_mul,Nat.one_mul] at eq h <;>
    cases b <;> cases pick : a.chooseZ p <;>
    simp [parentAt,childAt,face,debit,Interpolate.sourceLength,
      Interpolate.targetLength,Shape.reflect,Shape.turn,held,sw,pick] <;> omega

theorem root_change (f : Fits a e j) (l : Layout s j) (h : Rank j.batch)
    (i : Fin s) :
    (l.start i).x = (l.next h i).x + debit e (RunClock.bit l.active h i) := by
  rw [← ClockPlan.active_child, ClockPlan.advance]
  by_cases hi : i ∈ l.active.roots
  · rw [ite_eq_left hi, ClockPlan.active_parent _ _ hi]
    have hc := shape_change f (decide (i ∈ l.active.exchange h))
    by_cases held : j.batch.held = 0
    · simpa [RunClock.bit,hi,held] using hc
    simpa [RunClock.bit,hi,held,show ¬ 0 = j.batch.held from Ne.symm held] using hc
  simp [RunClock.bit,hi,debit]

def shrink (c : Bits) : List Stamp → ℕ
  | [] => 0
  | e::es => debit e (c 0) + shrink (skip c 1) es

theorem shrink_pair (c : Bits) (p : Pair) (two : TwoMoves c 0) (es : List Stamp) :
    shrink c (steps p ++ es) = p.h + shrink (skip c 4) es := by
  obtain ⟨f,g,h⟩ := two
  change c 0 = none ∨ c 1 = none at f
  change c 2 = none ∨ c 3 = none at g
  change c 0 = some false ∨ c 1 = some false ↔ c 2 = none ∧ c 3 = none at h
  have eq : skip (skip (skip (skip c 1) 1) 1) 1 = skip c 4 := by
    rw [skip_add,skip_add,skip_add]
  simp only [steps,List.cons_append,List.nil_append,shrink,debit,
    Bool.false_eq_true,↓reduceIte,eq]
  simp only [skip,Nat.add_zero,Nat.reduceAdd]
  by_cases idle : c 2 = none ∧ c 3 = none
  · rcases h.mpr idle with a|a <;> rcases f with f|f <;> simp_all
  · have v := mt h.mp idle
    have v₀ : c 0 ≠ some false := fun e => v (Or.inl e)
    have v₁ : c 1 ≠ some false := fun e => v (Or.inr e)
    rcases g with g|g
    · have ne : c 3 ≠ none := fun e => idle ⟨g,e⟩
      simp [v₀,v₁,g,ne]
    · have ne : c 2 ≠ none := fun e => idle ⟨e,g⟩
      simp [v₀,v₁,g,ne]

theorem shrink_amount (ps : List Pair) {c : Bits} (ok : Legal c ps) :
    shrink c (ps.flatMap steps) = (ps.map Pair.h).sum := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,shrink_pair _ _ (ok 0 (by simp)),List.map_cons,List.sum_cons]
    exact congrArg (p.h + ·) (ih (Legal.suffix (ps:=[p]) (qs:=ps) ok))

end
end ThinMatmul.LiveCap.Inventory
