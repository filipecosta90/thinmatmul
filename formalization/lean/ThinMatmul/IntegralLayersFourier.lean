import ThinMatmul.IntegralLayersRows
import ThinMatmul.Fourier
import ThinMatmul.LayerShear

/-!
# Clearing positive and negative powers of an actual Fourier factor

Let h map the coefficient ring into a ring in which the common
multiple L is a unit. On the positive side use L F. On the negative
side use (L/q) J F, which is integral because q divides L. Their
iterates clear one copy of L at each step. Multiply by the remaining
power of L to obtain the common exponent H for all matrix entries.
-/
namespace ThinMatmul.IntegralLayers
open Lean.Grind SpareCopies
attribute [local instance] Semiring.natCast
universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] {I : Type}
    {h : Copies.Hom R K} {L : R} {m H : Nat}

structure Lift (h : Copies.Hom R K) (L : R) (A : Iso K I) where
  up : Op R I
  down : Op R I
  up_eq : ∀ x, h.map ∘ up x = scale (h.map L) (A.f (h.map ∘ x))
  down_eq : ∀ x, h.map ∘ down x = scale (h.map L) (A.g (h.map ∘ x))

namespace Lift
variable {A : Iso K I} (w : Lift h L A)

def forward : Nat → Op R I
  | 0 => id
  | n+1 => w.up ∘ forward n

def backward : Nat → Op R I
  | 0 => id
  | n+1 => backward n ∘ w.down

theorem forward_eq (m : Nat) (x : Vec R I) :
    h.map ∘ w.forward m x = scale (h.map L ^ m) ((A.power m).f (h.map ∘ x)) := by
  induction m with
  | zero =>
    funext i
    rw [Semiring.pow_zero,scale,Semiring.one_mul]; rfl
  | succ m ih =>
    rw [forward,Function.comp_apply,w.up_eq,ih,A.lf.mul,A.succ_f,Semiring.pow_succ]
    funext i
    simp only [scale]
    grind

theorem backward_eq (m : Nat) (x : Vec R I) :
    h.map ∘ w.backward m x = scale (h.map L ^ m) ((A.power m).g (h.map ∘ x)) := by
  induction m generalizing x with
  | zero =>
    funext i
    rw [Semiring.pow_zero,scale,Semiring.one_mul]; rfl
  | succ m ih =>
    rw [backward,Function.comp_apply,ih,w.down_eq,(A.power m).lg.mul,Semiring.pow_succ]
    funext i
    simp only [scale,Semiring.mul_assoc]
    rfl

def atPower (neg : Bool) (le : m ≤ H) (x : Vec R I) (i : I) : Coeff h L H :=
  let c : Coeff h L m := if neg then
      ⟨(A.power m).g (h.map ∘ x) i,w.backward m x i,congrFun (w.backward_eq m x) i⟩
    else ⟨(A.power m).f (h.map ∘ x) i,w.forward m x i,congrFun (w.forward_eq m x) i⟩
  c.raise le

def entry [DecidableEq I] (neg : Bool) (le : m ≤ H) (i j : I) : Coeff h L H :=
  w.atPower neg le (Layer.delta j) i

theorem entry_raw [DecidableEq I] (neg : Bool) (le : m ≤ H) (i j : I) :
    (w.entry neg le i j).raw =
      (if neg then (A.power m).g else (A.power m).f) (Layer.delta j) i := by
  have e : h.map ∘ (Layer.delta (K := R) j) = Layer.delta j := by
    funext k
    by_cases eq : k = j <;> simp [Layer.delta,eq,h.one,h.zero]
  cases neg <;> simp only [entry,atPower,Coeff.raise,e,ite_true,Bool.false_eq_true,ite_false]

end Lift

namespace FourierPower
open ThinMatmul.Fourier
variable {q l : Nat} {ζ : R} {c : K} (h : Copies.Hom R K)

theorem cast (n : Nat) : h.map (n : R) = (n : K) := by
  induction n with
  | zero => rw [Semiring.natCast_zero,Semiring.natCast_zero,h.zero]
  | succ n ih => rw [Semiring.natCast_succ,Semiring.natCast_succ,h.add,h.one,ih]

theorem principal (p : Principal q ζ) : Principal q (h.map ζ) := by
  intro k
  have e := congrArg h.map (p k)
  rw [geom,Panel.through_total _ _ h.map h.add] at e
  simp only [map_pow] at e
  rw [geom,e]
  split
  · exact cast h _
  · exact h.zero

theorem transform (ζ : R) (x : Fin q → R) : h.map ∘ F ζ x = F (h.map ζ) (h.map ∘ x) := by
  funext i
  rw [Function.comp_apply,F,F,Panel.through_total _ _ h.map h.add]
  simp only [Fourier.entry,h.mul,map_pow,Function.comp_apply]

theorem transform_entry (ζ : R) (x : Fin q → R) (i : Fin q) :
    h.map (F ζ x i) = F (h.map ζ) (h.map ∘ x) i :=
  congrFun (transform h ζ x) i

variable (p : Principal q ζ) (div : q ∣ l) (unit : c*(l : K) = 1)

/-- The inverse of q is obtained from a single inverse of L. -/
def matrix : Iso K (Fin q) :=
  Fourier.iso (principal h p) _ (unit_divisor div c unit)

def lift : Lift h (l : R) (matrix h p div unit) where
  up x := scale (l : R) (F ζ x)
  down x i := ((l/q : Nat) : R) * F ζ x (J i)
  up_eq x := by
    funext i
    rw [Function.comp_apply,scale,h.mul,transform_entry]
    rfl
  down_eq x := by
    funext i
    change h.map (((l/q : Nat) : R) * F ζ x (J i)) =
      h.map (l : R) * ((c * ((l/q : Nat) : K)) * F (h.map ζ) (h.map ∘ x) (J i))
    rw [h.mul,cast,cast,transform_entry]
    grind

theorem clear (neg : Bool) (le : m ≤ H) (i j : Fin q) :
    h.map (((lift h p div unit).entry neg le i j).cleared) =
      (l : K)^H * (if neg then ((matrix h p div unit).power m).g
        else ((matrix h p div unit).power m).f) (Layer.delta j) i := by
  rw [Coeff.eq,cast,Lift.entry_raw]

end FourierPower
end ThinMatmul.IntegralLayers
