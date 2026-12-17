import ThinMatmul.WindowRoots

/-!
# Windows with changing active roots

A decision may depend on previous digits and on the held ranks. For
each row we give a chart for its active root. We check each earlier
diagonal separately in that chart. Neither a common partition of all
roots nor a bound on the joint size of their parts is required.
-/
namespace ThinMatmul.Window
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies
universe u
variable {K : Type u} [CommRing K] {S : Type} {P Q : Nat} {R : S → S → Prop}
         {h : List (Op K S)} {a : Action K S}

/-- Keep the witness beside the occurrence. Looking it up by equality
of operators would require a comparison of arbitrary functions. -/
inductive Chart.Factors (c : Chart K S P Q) : List (Op K S) → Type u where
  | nil : c.Factors []
  | cons {f : Op K S} {t : List (Op K S)}
      (one : c.Factorization f) (rest : c.Factors t) : c.Factors (f::t)

def Chart.Factors.product {c : Chart K S P Q} :
    {l : List (Op K S)} → c.Factors l → c.Factorization (compose l)
  | _, .nil => c.identity
  | _, .cons f rest => c.join f rest.product

def Chart.factors (c : Chart K S P Q) :
    (l : List (Op K S)) → (∀ f ∈ l, c.Factorization f) → c.Factors l
  | [], _ => .nil
  | a::l, p => .cons (p a List.mem_cons_self)
      (c.factors l fun f hf => p f (List.mem_cons_of_mem _ hf))

structure View (P Q : Nat) (R : S → S → Prop) (h : List (Op K S)) (a : Action K S)
    (s : S) where
  c : Chart K S P Q
  i : Sigma c.I
  j : c.J
  here : c.locate (i,j) = s
  current : c.Models a
  past : c.Factors h
  rise : ∀ k : Sigma c.I, k.1 ∈ c.move.near i.1 → R s (c.locate (k,j))

namespace View
variable {s : S} (d : View P Q R h a s)

def row : Row K S (Q * P) := d.c.row d.past.product d.i d.j

theorem main : d.row.main = (s,1) := congrArg (fun t => (t,(1 : K))) d.here

theorem source (e : S × K) (he : e ∈ d.row.extra) : R s e.1 := by
  obtain ⟨k,hk,r⟩ := d.c.source d.past.product d.i d.j e he
  rw [r]
  exact d.rise k hk

theorem eval (v : Vec K S) :
    d.row.eval (compose (h ++ [a.diag]) v) = compose h (a.full v) s := by
  have append (l : List (Op K S)) : compose (l ++ [a.diag]) v = compose l (a.diag v) := by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.cons_append,compose,Function.comp_apply,ih]
  rw [append,row,d.c.cancel d.current,d.here]

end View

/-- The history parameter is determined by the preceding moves. -/
inductive Sequence (P Q : Nat) (R : S → S → Prop) :
    List (Op K S) → List (Action K S) → Type (max 1 u) where
  | nil {h : List (Op K S)} : Sequence P Q R h []
  | cons {h : List (Op K S)} {a : Action K S} {l : List (Action K S)} (views : ∀ s, View P Q R h a s)
      (tail : Sequence P Q R (h ++ [a.diag]) l) : Sequence P Q R h (a::l)

namespace Sequence
variable {l : List (Action K S)}

def program : {h : List (Op K S)} → {l : List (Action K S)} →
    Sequence P Q R h l → List (Step K S (Q * P))
  | _, _, .nil => []
  | _, _, .cons views tail => program tail ++ [fun s => (views s).row]

theorem size (d : Sequence P Q R h l) : d.program.length = l.length := by
  induction d with
  | nil => rfl
  | cons _ _ ih => simp [program,ih]

theorem edges (d : Sequence P Q R h l) (f : Step K S (Q * P)) (hf : f ∈ d.program)
    (s : S) : (f s).main = (s,1) ∧ ∀ a ∈ (f s).extra, R s a.1 := by
  induction d with
  | nil => simp [program] at hf
  | cons views _ ih =>
    rw [program,List.mem_append,List.mem_singleton] at hf
    rcases hf with h | rfl
    · exact ih h
    · exact ⟨(views s).main,(views s).source⟩

theorem telescope (d : Sequence P Q R h l) (v : Vec K S) :
    Layer.run d.program (compose (h ++ l.map Action.diag) v) =
      compose h (compose (l.map Action.full) v) := by
  induction d with
  | nil => simp only [program,List.map_nil,List.append_nil]; rfl
  | @cons h a l views _ ih =>
    rw [program,Layer.run_append,List.map_cons,List.map_cons,
      show h ++ a.diag :: l.map Action.diag = (h ++ [a.diag]) ++ l.map Action.diag
        by simp,ih]
    exact funext fun s => (views s).eval (compose (l.map Action.full) v)

theorem run (d : Sequence P Q R [] l) (v : Vec K S) :
    Layer.run d.program (compose (l.map Action.diag) v) = compose (l.map Action.full) v :=
  d.telescope v

end Sequence
end ThinMatmul.Window
