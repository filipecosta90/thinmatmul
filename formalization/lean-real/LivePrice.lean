import Adaptive
import LiveBoard

/-! A remaining width budget for each of the three dots. A legal
reader grows in one slot of each quartet. For the held dot, charge
the fourth slot independently of the chosen root. -/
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
open ReaderPolicy (TwoMoves choice)
open PackedHistory (History)
open ThinMatmul.Dyadic (Path)

abbrev Bits := ℕ → Option Bool

def skip (c : Bits) (k : ℕ) : Bits := fun j => c (k+j)

theorem skip_add (c : Bits) (k t : ℕ) : skip (skip c k) t = skip c (k+t) := by
  funext i; simp [skip, Nat.add_assoc]

def paysAt (i : Fin 3) (e : Stamp) (c : Option Bool) : Prop :=
  if i = 0 then e.2.1 = true ∧ e.2.2 = true
  else if e.2.1 then c ≠ none else c = some false

def fee (up : Bool) (i : Fin 3) (e : Stamp) (c : Option Bool) : ℕ := by
  classical
  exact if paysAt i e c then (if up then e.1.u else e.1.u-1) else 1

def price (up : Bool) (i : Fin 3) (c : Bits) : List Stamp → ℕ
  | [] => 1
  | e::es => fee up i e (c 0) * price up i (skip c 1) es

theorem price_append (up : Bool) (i : Fin 3) (c : Bits) (rs es : List Stamp) :
    price up i c (rs++es) = price up i c rs * price up i (skip c rs.length) es := by
  induction rs generalizing c with
  | nil =>
    have eq : skip c 0 = c := by funext x; simp [skip]
    simp [price,eq]
  | cons x xs ih =>
    simp only [List.cons_append,price,ih,Nat.mul_assoc,List.length_cons,skip_add]
    rw [Nat.add_comm 1]

theorem charge (up : Bool) (i : Fin 3) (c : Bits) (p : Pair) (h : TwoMoves c 0) :
    price up i c (steps p) = if up then p.u else p.u-1 := by
  by_cases zero : i = 0
  · simp [steps,price,fee,paysAt,zero]
  obtain ⟨f,g,h⟩ := h
  change c 0 = none ∨ c 1 = none at f
  change c 2 = none ∨ c 3 = none at g
  change c 0 = some false ∨ c 1 = some false ↔ c 2 = none ∧ c 3 = none at h
  have eq := h.mpr
  simp only [steps,price,fee,paysAt,zero,↓reduceIte,skip,Bool.false_eq_true]
  by_cases idle : c 2 = none ∧ c 3 = none
  · obtain ⟨e,t⟩ := idle
    rcases eq ⟨e,t⟩ with a|a <;> rcases f with f|f <;> simp_all
  · have v := mt h.mp idle
    have v₀ : c 0 ≠ some false := fun e => v (Or.inl e)
    have v₁ : c 1 ≠ some false := fun e => v (Or.inr e)
    rcases g with g|g
    · have ne : c 3 ≠ none := fun e => idle ⟨g,e⟩
      simp [v₀,v₁,g,ne]
    · have ne : c 2 ≠ none := fun e => idle ⟨e,g⟩
      simp [v₀,v₁,g,ne]

def Legal (c : Bits) (ps : List Pair) :=
  ∀ k, k < ps.length → TwoMoves c (4*k)

variable {ps qs : List Pair} {c₀ : Bits}
theorem Legal.prefix (h : Legal c₀ (ps++qs)) : Legal c₀ ps := by
  intro k hk
  exact h k (by rw [List.length_append];omega)

theorem Legal.suffix (h : Legal c₀ (ps++qs)) : Legal (skip c₀ (4*ps.length)) qs := by
  intro k hk
  have e := h (ps.length+k) (by rw [List.length_append];omega)
  rw [Nat.mul_add] at e
  simpa only [TwoMoves,skip,Nat.add_assoc] using e

theorem steps_length (ps : List Pair) : (ps.flatMap steps).length = 4*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      show (steps p).length = 4 by rfl];omega

private theorem split_path {p : Pair} {lo hi : ℕ} {qs : List Pair} (h : Path (qs++[p]) lo hi) :
    Path qs lo p.after ∧ p.Valid ∧ p.before = hi := by
  induction qs generalizing lo with
  | nil =>
    cases h with
    | cons valid tail =>
      cases tail
      exact ⟨.nil _,valid,rfl⟩
  | cons q qs ih =>
    cases h with
    | cons valid tail =>
      obtain ⟨f,g,t⟩ := ih tail
      exact ⟨.cons valid f,g,t⟩



theorem path_price (i : Fin 3) {lo hi : ℕ} (h : Path ps.reverse lo hi) (ok : Legal c₀ ps) :
    price true i c₀ (ps.flatMap steps) * lo = price false i c₀ (ps.flatMap steps) * hi := by
  induction ps generalizing hi c₀ with
  | nil => cases h; rfl
  | cons p ps ih =>
    rw [List.reverse_cons] at h
    obtain ⟨path,hp,rfl⟩ := split_path h
    have two := ok 0 (by simp)
    have next := ih path (Legal.suffix (ps:=[p]) (qs:=ps) ok)
    rw [show 4*[p].length=4 by rfl] at next
    rw [List.flatMap_cons,price_append,price_append false,charge _ _ _ _ two,charge _ _ _ _ two]
    change p.u * price true i (skip c₀ 4) _ * lo =
      (p.u-1)*price false i (skip c₀ 4) _ * p.before
    rw [Nat.mul_assoc,next,Pair.after,Pair.before]
    ac_rfl

end
end ThinMatmul.LiveCap.Inventory
