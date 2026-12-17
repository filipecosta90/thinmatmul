import ThinMatmul.GradedExpansionWindow
import ThinMatmul.GradedMomentsArray

/-!
# Local rows of the first-input map

A row has one grade-preserving default edge and at most P further
edges. A zero coefficient on the default edge implements a zero wire.
The one-factor expansion plan indexes the extra edges by Fin P.
-/
namespace ThinMatmul.Layer
open Lean.Grind ThinMatmul.GradedExpansion
open ThinMatmul.GradedExpansion.Plan (sumOn sumOn_cons sumOn_nil)
universe u v
variable {K : Type u} {S T : Type} {P : Nat}

structure Row (K : Type u) (S : Type) (P : Nat) where
  main : S × K
  extra : List (S × K)
  fit : extra.length ≤ P

abbrev Step (K : Type u) (S : Type) (P : Nat) := S → Row K S P

namespace Row
variable (r : Row K S P)

def map (f : S → T) : Row K T P where
  main := (f r.main.1,r.main.2)
  extra := r.extra.map fun a => (f a.1,a.2)
  fit := by rw [List.length_map]; exact r.fit

def single (s : S) (k : K) : Row K S P := ⟨(s,k),[],Nat.zero_le _⟩

def edge : Option (Fin P) → Option (S × K)
  | none => some r.main
  | some i => r.extra[i.val]?

def read (v : S → K) [CommRing K] (a : S × K) := a.2 * v a.1

variable [CommRing K]

def eval (v : S → K) : K := read v r.main + sumOn r.extra (read v)

theorem eval_map (f : S → T) (v : T → K) :
    (r.map f).eval v = r.eval (v ∘ f) := by
  simp only [eval, map, sumOn, List.map_map, Function.comp_def, read]
  rfl

theorem eval_single (s : S) (k : K) (v : S → K) :
    (single (P := P) s k).eval v = k * v s := by
  simp [single, eval, read, Semiring.add_zero]

end Row

def applyStep [CommRing K] (f : Step K S P) (v : S → K) : S → K :=
  fun s => (f s).eval v

def run [CommRing K] (l : List (Step K S P)) (v : S → K) := l.foldl (fun x f => applyStep f x) v

theorem run_append [CommRing K] (l m : List (Step K S P)) (v : S → K) :
    run (l++m) v = run m (run l v) := by rw [run, List.foldl_append]; rfl

def edge (l : List (Step K S P)) (j : Nat) (s : S) : Move P → Option (S × K)
  | [q] => l[j]?.bind fun f => (f s).edge q
  | _ => none

variable [CommRing K]

def compile (l : List (Step K S P)) (stop : Nat → S → Bool) : Plan K S 1 P where
  stored := stop
  allow j s e := (edge l j s e).isSome
  prev j s e := ((edge l j s e).getD (s,0)).1
  mul j s e := ((edge l j s e).getD (s,0)).2

private theorem enumerate {U : Type v} (l : List U) (P : Nat) (fit : l.length ≤ P) :
    (List.finRange P).filterMap (fun i => l[i.val]?) = l := by
  have range : (List.finRange P).map Fin.val = List.range P := by
    apply List.ext_getElem <;> simp
  rw [show (fun i : Fin P => l[i.val]?) = (fun j => l[j]?) ∘ Fin.val by rfl,
    ← List.filterMap_map, range]
  suffices h : ∀ n, (List.range n).filterMap (fun i => l[i]?) = l.take n by
    rw [h, List.take_of_length_le fit]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih]
    by_cases h : n < l.length
    · rw [List.take_succ_eq_append_getElem h, List.filterMap_cons, List.getElem?_eq_getElem h]
      rfl
    · simp [List.getElem?_eq_none (by omega : l.length ≤ n),
        List.take_of_length_le (by omega : l.length ≤ n), List.take_of_length_le (by omega : l.length ≤ n+1)]

private theorem filtered (l : List (Move P)) (f : Move P → Option (S × K))
    (s : S) (v : S → K) :
    sumOn (l.filter fun e => (f e).isSome) (fun e => Row.read v ((f e).getD (s,0))) =
    sumOn (l.filterMap f) (Row.read v) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases h : f e <;> simp [h,ih]

theorem eval_step (l : List (Step K S P)) (stop : Nat → S → Bool) (j : Nat)
    (f : Step K S P) (hf : l[j]? = some f) (v : S → K) (s : S) :
    let p := compile l stop
    sumOn (p.edges j s) (fun e => p.mul j s e * v (p.prev j s e)) = applyStep f v s := by
  have letters : WeightedRows.words (Plan.letters P) 1 =
      [none] :: (List.finRange P).map (fun i => [some i]) := by
    simp only [WeightedRows.words, Plan.letters, List.map_singleton, List.flatMap_cons,
      List.singleton_append, List.flatMap_map]
    generalize List.finRange P = l
    induction l <;> simp_all
  have exactRows :
      (WeightedRows.words (Plan.letters P) 1).filterMap (edge l j s) =
        (f s).main :: (f s).extra := by
    rw [letters, List.filterMap_cons, List.filterMap_map]
    simp only [edge, hf, Option.bind_some, Row.edge, Function.comp_def]
    rw [enumerate _ _ (f s).fit]
  exact (filtered _ (edge l j s) s v).trans (by rw [exactRows, sumOn_cons]; rfl)

theorem eval_prefix (l : List (Step K S P)) (stop : Nat → S → Bool)
    (v : S → K) (j : Nat) (fit : j ≤ l.length) :
    (compile l stop).eval v j = run (l.take j) v := by
  induction j with
  | zero => simp [Plan.eval, run]
  | succ j ih =>
    have h : j < l.length := fit
    rw [List.take_succ_eq_append_getElem h, run_append]
    funext s
    rw [Plan.eval, ih (by omega)]
    exact eval_step _ _ _ _ (List.getElem?_eq_getElem h) _ s

theorem eval_compile (l : List (Step K S P)) (stop : Nat → S → Bool) (v : S → K) :
    (compile l stop).eval v l.length = run l v := by
  rw [eval_prefix l stop v _ (Nat.le_refl _), List.take_length]

theorem source (l : List (Step K S P)) (stop : Nat → S → Bool)
    (j : Nat) (s : S) (e : Move P) (h : e ∈ (compile l stop).edges j s) :
    ∃ f, l[j]? = some f ∧
      ((changes e = 0 ∧ (compile l stop).prev j s e = (f s).main.1) ∨
       (changes e = 1 ∧ ∃ b, ((compile l stop).prev j s e,b) ∈ (f s).extra)) := by
  have len := ((WeightedRows.mem_words _ _ _).mp (List.mem_filter.mp h).1).1
  have yes : (edge l j s e).isSome := (List.mem_filter.mp h).2
  obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp len
  cases hstep : l[j]? with
  | none => simp [edge, hstep] at yes
  | some f =>
    refine ⟨f,rfl,?_⟩
    cases q with
    | none => left; simp [compile, edge, hstep, Row.edge, changes]
    | some i =>
      right
      cases hex : (f s).extra[i.val]? with
      | none => simp [edge, hstep, Row.edge, hex] at yes
      | some a =>
        refine ⟨by simp [changes],a.2,?_⟩
        simpa only [compile, edge, hstep, Option.bind_some, Row.edge, hex, Option.getD_some]
          using List.mem_of_getElem? hex

end ThinMatmul.Layer
