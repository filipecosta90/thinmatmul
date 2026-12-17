import ThinMatmul.WindowPower

/-!
# Evaluation of the tensor plan

Composition holds on arbitrary input arrays, including arrays that
do not split as pure tensors.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies ThinMatmul.GradedExpansion
open ThinMatmul.GradedExpansion.Plan (sumOn sumOn_cons sumOn_nil)
universe u
variable {K : Type u} [CommRing K] {S : Type} {P : Nat}

def one (p : Plan K S 1 P) (j : Nat) : Op K S :=
  fun x s => sumOn (p.edges j s) fun e => p.mul j s e * x (p.prev j s e)

theorem one_linear (p : Plan K S 1 P) (j : Nat) : Linear (one p j) := by
  constructor
  · intro x y
    funext s
    simp only [one,plus]
    induction p.edges j s <;> simp_all only [sumOn_cons,sumOn_nil] <;> grind
  · intro a x
    funext s
    simp only [one,scale]
    induction p.edges j s <;> simp_all only [sumOn_cons,sumOn_nil] <;> grind

theorem distribute {U V : Type} (l : List U) (r : U → List V) (f : V → K) :
    sumOn (l.flatMap r) f = sumOn l (fun x => sumOn (r x) f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,sumOn_cons,← ih]
    simp only [sumOn,List.map_append,GradedMoments.append_sum]

theorem sum_map {U V : Type} (l : List U) (g : U → V) (f : V → K) :
    sumOn (l.map g) f = sumOn l (fun x => f (g x)) := by
  simp only [sumOn,List.map_map,Function.comp_def]

theorem sum_scale {U : Type} (l : List U) (a : K) (b c : U → K) :
    sumOn l (fun i => a * b i * c i) = a * sumOn l (fun i => b i * c i) := by
  induction l <;> simp_all only [sumOn_cons,sumOn_nil] <;> grind

variable (p : Plan K S 1 P)

theorem power_step (j t : Nat) (s : Tuple S t) (x : Vec K (Tuple S t)) :
    sumOn (choices p j t s) (fun e => weight p j t s e * x (previous p j t s e)) =
    power (one p j) t x s := by
  induction t with
  | zero =>
    change (1:K) * x s + 0 = x s
    rw [Semiring.one_mul,Semiring.add_zero]
  | succ t ih =>
    rw [next,distribute,power]
    change _ = sumOn (p.edges j s.1) (fun e => p.mul j s.1 e *
      power (one p j) t (fun k => x (p.prev j s.1 e,k)) s.2)
    rw [single_edges,sum_map]
    refine congrArg (sumOn (singles p j s.1)) ?_
    funext a
    rw [sum_map]
    exact (sum_scale (choices p j t s.2) (p.mul j s.1 [a]) (weight p j t s.2)
      (fun e => x (p.prev j s.1 [a],previous p j t s.2 e))).trans
      (congrArg (p.mul j s.1 [a] * ·) (ih s.2 (fun k => x (p.prev j s.1 [a],k))))

def series : Nat → Op K S
  | 0 => id
  | j+1 => one p j ∘ series j

theorem series_linear (j : Nat) : Linear (series p j) := by
  induction j with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | succ j ih => exact (one_linear _ _).comp ih

theorem plan_eval (all : Schedule S) (t : Nat) (stop : Nat → Tuple S t → Bool)
    (x : Vec K (Tuple S t)) (j : Nat) :
    (plan p t stop).eval x j = power (series p j) t x := by
  induction j with
  | zero => rw [series,power_id]; rfl
  | succ j ih =>
    rw [series,← power_comp all (one_linear _ _) (series_linear _ _) t]
    funext s
    rw [Plan.eval,ih]
    exact power_step p j t s _

variable (l : List (Step K S P))

def base := compile l (fun _ _ => false)

theorem series_eq : series (base l) l.length = Layer.run l := by
  have general (x : Vec K S) (j : Nat) : series (base l) j x = (base l).eval x j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [series,Function.comp_apply,ih]; rfl
  funext x
  exact (general x l.length).trans (eval_compile _ _ _)

theorem eval (all : Schedule S) (t : Nat) (stop : Nat → Tuple S t → Bool)
    (x : Vec K (Tuple S t)) :
    (plan (base l) t stop).eval x l.length = power (Layer.run l) t x := by
  rw [plan_eval _ all,series_eq]

end ThinMatmul.WindowPower
