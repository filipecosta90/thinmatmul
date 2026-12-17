import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite product of marks and independent refresh bits. All histories
include a bit on a skipped step, even though that bit has no effect. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace ThinMatmul.Border.Refresh

abbrev Path := List (Fin 3 × Bool)

def expect (z : Fin 3 → ℝ) : List ℝ → (Path → ℝ) → ℝ
  | [], f => f []
  | t::ts, f => ∑ j, z j * ((1-t)*expect z ts (fun w => f ((j,false)::w)) +
    t*expect z ts (fun w => f ((j,true)::w)))

def Valid (z : Fin 3 → ℝ) := (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1
def Ready (ts : List ℝ) := ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1/2

def edge (o j i : Fin 3) := decide (j ≠ o ∧ i ≠ j ∧ i ≠ o)
def award (o j i : Fin 3) (t : ℝ) (b : Bool) : ℝ :=
  if edge o j i then (if b then 1 else 2)*(-Real.logb 2 (1-t)) else 0
def change (o j i : Fin 3) (b : Bool) : ℝ :=
  if edge o j i && b then 1 else 0

def lastMark : Fin 3 → Path → Fin 3
  | o, [] => o
  | o, (j,b)::w => lastMark (if b then j else o) w

abbrev Reward := Fin 3 → Fin 3 → ℝ → Bool → ℝ

def tally (a : Reward) : List ℝ → Fin 3 → Path → ℝ
  | t::ts, o, (j,b)::w => a o j t b + tally a ts (if b then j else o) w
  | _, _, _ => 0

def rewards (i : Fin 3) := tally (fun o j => award o j i)
def swaps (i : Fin 3) := tally (fun o j _ => change o j i)

variable {z : Fin 3 → ℝ} {ts us : List ℝ} {t : ℝ} {f g : Path → ℝ}

theorem Ready.tail (ht : Ready (t::ts)) : Ready ts := fun _ h => ht _ (List.mem_cons_of_mem _ h)
theorem Ready.head (ht : Ready (t::ts)) : 0 ≤ t ∧ t ≤ 1/2 := ht _ List.mem_cons_self
theorem Ready.append (ht : Ready ts) (hu : Ready us) : Ready (ts++us) :=
  fun i hi => (List.mem_append.mp hi).elim (ht i) (hu i)

@[simp] theorem expect_nil (z : Fin 3 → ℝ) (f : Path → ℝ) : expect z [] f = f [] := rfl

theorem expect_cons (z : Fin 3 → ℝ) (t : ℝ) (ts : List ℝ) (f : Path → ℝ) :
    expect z (t::ts) f = ∑ j, z j * ((1-t)*expect z ts (fun w => f ((j,false)::w)) +
      t*expect z ts (fun w => f ((j,true)::w))) := rfl

theorem expect_mono (hz : Valid z) (ht : Ready ts)
    (h : ∀ w : Path, w.length = ts.length → f w ≤ g w) : expect z ts f ≤ expect z ts g := by
  induction ts generalizing f g with
  | nil => exact h [] rfl
  | cons t ts ih =>
    rw [expect_cons,expect_cons]
    refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (ih ht.tail ?_) (by linarith [ht.head.2]))
      (mul_le_mul_of_nonneg_left (ih ht.tail ?_) ht.head.1)) (hz.1 j))
    · intro w len
      exact h _ (by simp [len])
    intro w len
    exact h _ (by simp [len])

theorem expect_eq (z : Fin 3 → ℝ) (h : ∀ w : Path, w.length = ts.length → f w = g w) :
    expect z ts f = expect z ts g := by
  induction ts generalizing f g with
  | nil => exact h [] rfl
  | cons t ts ih =>
    rw [expect_cons,expect_cons]
    refine Finset.sum_congr rfl (fun j _ => congrArg (z j * ·)
      (congrArg₂ (· + ·) (congrArg ((1-t)*·) (ih ?_)) (congrArg (t*·) (ih ?_))))
    · intro w len
      exact h _ (by simp [len])
    intro w len
    exact h _ (by simp [len])

theorem expect_const (hz : Valid z) (ts : List ℝ) (c : ℝ) :
    expect z ts (fun _ => c) = c := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [expect_cons,ih,← Finset.sum_mul,hz.2]
    ring

theorem expect_add (z : Fin 3 → ℝ) (ts : List ℝ) (f g : Path → ℝ) :
    expect z ts (fun w => f w + g w) = expect z ts f + expect z ts g := by
  induction ts generalizing f g with
  | nil => rfl
  | cons t ts ih =>
    rw [expect_cons,expect_cons,expect_cons,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [ih (fun w => f (_::w)) (fun w => g (_::w)),ih (fun w => f (_::w)) (fun w => g (_::w))]
    ring

theorem expect_mul (z : Fin 3 → ℝ) (ts : List ℝ) (c : ℝ) (f : Path → ℝ) :
    expect z ts (fun w => c*f w) = c*expect z ts f := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    rw [expect_cons,expect_cons,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ih (fun w => f ((j,false)::w)), ih (fun w => f ((j,true)::w))]
    ring

theorem expect_append (z : Fin 3 → ℝ) (ts us : List ℝ) (f : Path → ℝ) :
    expect z (ts++us) f = expect z ts (fun w => expect z us (fun y => f (w++y))) := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    rw [List.cons_append,expect_cons,expect_cons]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ih,ih]
    rfl

theorem lastMark_append (o : Fin 3) (w v : Path) :
    lastMark o (w++v) = lastMark (lastMark o w) v := by
  induction w generalizing o with
  | nil => rfl
  | cons h w ih => exact ih _

theorem tally_append (a : Reward) (o : Fin 3) {w : Path} (len : w.length=ts.length)
    (us : List ℝ) (v : Path) :
    tally a (ts++us) o (w++v) = tally a ts o w + tally a us (lastMark o w) v := by
  induction ts generalizing o w with
  | nil => simp at len;subst w;simp [lastMark,tally]
  | cons t ts ih =>
    cases w with
    | nil => simp at len
    | cons h w =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp [tally,lastMark,ih _ len,add_assoc]

end ThinMatmul.Border.Refresh
