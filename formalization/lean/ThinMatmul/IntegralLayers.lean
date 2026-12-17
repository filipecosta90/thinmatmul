import ThinMatmul.BaseChange
import ThinMatmul.WindowBands

/-!
# Clearing one denominator per sparse layer

The same exponent is used for every row and every edge, including
identity wires and zero coefficients. The two evaluations use the
same list of addresses. Work in an arbitrary ring mapping into a
second ring, for example the localization obtained by inverting L.
-/
namespace ThinMatmul.IntegralLayers
open Lean.Grind Layer GradedExpansion
open GradedExpansion.Plan (sumOn sumOn_nil sumOn_cons)
universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
    {h : Copies.Hom R K} {L : R} {m n P : Nat} {S : Type}

theorem map_pow (h : Copies.Hom R K) (x : R) (n : Nat) :
    h.map (x^n) = (h.map x)^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero,h.one]
  | succ n ih => rw [Semiring.pow_succ,Semiring.pow_succ,h.mul,ih]

structure Coeff (h : Copies.Hom R K) (L : R) (m : Nat) where
  raw : K
  cleared : R
  eq : h.map cleared = h.map L ^ m * raw

namespace Coeff

def integral (h : Copies.Hom R K) (L : R) (m : Nat) (x : R) : Coeff h L m :=
  ⟨h.map x,L^m*x,by rw [h.mul,map_pow]⟩

def raise (c : Coeff h L m) (le : m ≤ n) : Coeff h L n :=
  ⟨c.raw,L^(n-m)*c.cleared,by
    rw [h.mul,map_pow,c.eq,← Semiring.mul_assoc,← Semiring.pow_add,Nat.sub_add_cancel le]⟩

/-- An inverse factor whose denominator divides the common multiple. -/
def inverse (h : Copies.Hom R K) {q L r : R} (mult : L = r*q)
    (inv : K) (e : h.map q * inv = 1) : Coeff h L 1 :=
  ⟨inv,r,by rw [mult,h.mul,Semiring.pow_one,Semiring.mul_assoc,e,Semiring.mul_one]⟩

def times (x : Coeff h L m) (y : Coeff h L n) : Coeff h L (m+n) :=
  ⟨x.raw*y.raw,x.cleared*y.cleared,by rw [h.mul,x.eq,y.eq,Semiring.pow_add]; grind⟩

def plus (x y : Coeff h L m) : Coeff h L m :=
  ⟨x.raw+y.raw,x.cleared+y.cleared,by rw [h.add,x.eq,y.eq,Semiring.left_distrib]⟩

def idle (h : Copies.Hom R K) (L : R) (m : Nat) : Coeff h L m :=
  ⟨1,L^m,by rw [map_pow,Semiring.mul_one]⟩

end Coeff

def coeffs {X : Type u} {Y : Type v} (f : X → Y) (r : Row X S P) : Row Y S P where
  main := (r.main.1,f r.main.2)
  extra := r.extra.map (fun e => (e.1,f e.2))
  fit := by rw [List.length_map]; exact r.fit

structure Factor (h : Copies.Hom R K) (L : R) (S : Type) (P : Nat) where
  exponent : Nat
  rows : Step (Coeff h L exponent) S P

namespace Factor
variable (a : Factor h L S P)

def raw : Step K S P := fun s => coeffs Coeff.raw (a.rows s)
def cleared : Step R S P := fun s => coeffs Coeff.cleared (a.rows s)

def idle (h : Copies.Hom R K) (L : R) (m : Nat) : Factor h L S P :=
  ⟨m,fun s => Row.single s (Coeff.idle h L m)⟩

theorem idle_raw (v : S → K) :
    applyStep (idle (S := S) (P := P) h L m).raw v = v := by
  funext s
  change (Row.single (P := P) s (1 : K)).eval v = _
  rw [Row.eval_single,Semiring.one_mul]

theorem idle_cleared (v : S → R) :
    applyStep (idle (S := S) (P := P) h L m).cleared v = fun s => L^m*v s := by
  funext s
  exact Row.eval_single _ _ _

private theorem each (l : List (S × Coeff h L m)) (v : S → R) (w : S → K) (d : K)
    (e : ∀ i, h.map (v i) = d*w i) :
    h.map (sumOn (l.map (fun x => (x.1,x.2.cleared))) (Row.read v)) =
    (h.map L ^ m * d) * sumOn (l.map (fun x => (x.1,x.2.raw))) (Row.read w) := by
  induction l with
  | nil => rw [List.map_nil,List.map_nil,sumOn_nil,sumOn_nil,h.zero,Semiring.mul_zero]
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,sumOn_cons,sumOn_cons,h.add,ih]
    simp only [Row.read,h.mul,x.2.eq,e]
    grind

theorem eval (v : S → R) (w : S → K) (d : K) (e : ∀ i, h.map (v i) = d*w i) (s : S) :
    h.map (applyStep a.cleared v s) =
      (h.map L ^ a.exponent * d) * applyStep a.raw w s :=
  each ((a.rows s).main :: (a.rows s).extra) v w d e

end Factor

variable (fs : List (Factor h L S P))

def exponent := (fs.map Factor.exponent).sum
def cleared := fs.map Factor.cleared
def raw := fs.map Factor.raw

theorem scaled (v : S → R) (w : S → K) (d : K) (e : ∀ i, h.map (v i) = d*w i) (s : S) :
    h.map (run (cleared fs) v s) =
      (h.map L ^ exponent fs * d) * run (raw fs) w s := by
  induction fs generalizing d v w with
  | nil => rw [show exponent ([] : List (Factor h L S P)) = 0 by rfl,
      Semiring.pow_zero,Semiring.one_mul]; exact e s
  | cons a fs ih =>
    have r := ih _ _ _ (a.eval v w d e)
    rw [exponent,List.map_cons,List.sum_cons,Semiring.pow_add]
    exact r.trans (congrArg (· * run (raw (a::fs)) w s) (by unfold exponent; grind))

theorem execution (v : S → R) (s : S) :
    h.map (run (cleared fs) v s) =
      h.map L ^ exponent fs * run (raw fs) (h.map ∘ v) s := by
  have e := scaled fs v (h.map ∘ v) 1 (by intro i; rw [Semiring.one_mul]; rfl) s
  rwa [Semiring.mul_one] at e

theorem bound (H : Nat) (small : ∀ f ∈ fs, f.exponent ≤ H) : exponent fs ≤ fs.length*H := by
  induction fs with
  | nil => simp [exponent]
  | cons a fs ih =>
    rw [exponent,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ H]
    exact Nat.add_le_add (small _ List.mem_cons_self)
      (ih (fun f hf => small f (List.mem_cons_of_mem _ hf)))

theorem prefix_execution (j : Nat) (v : S → R) (s : S) :
    h.map (run ((cleared fs).take j) v s) =
      h.map L ^ exponent (fs.take j) * run ((raw fs).take j) (h.map ∘ v) s := by
  rw [cleared,raw,← List.map_take,← List.map_take]
  exact execution (fs.take j) v s

end ThinMatmul.IntegralLayers
