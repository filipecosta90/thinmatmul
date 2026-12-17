import ThinMatmul.WindowSum

/-!
# The entrance test on tensor inputs

Lift validation through the independent spare-copy axes and t tensor
factors. It only masks input slots. In particular the cost does not
require a separate arithmetic computation for each ranked history.
-/
namespace ThinMatmul.SpareCopies
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] (h : Nat) (l : List (Factor K))

theorem perCopy_linear {f : Op K (coords l)} (hf : Linear f) :
    Linear (perCopy h l f) := by
  constructor
  · intro x y; funext z
    exact congrFun (hf.add (readCopy h l (unpack h l z).1 x)
      (readCopy h l (unpack h l z).1 y)) _
  · intro r x; funext z
    exact congrFun (hf.mul r (readCopy h l (unpack h l z).1 x)) _

theorem perCopy_comp (f g : Op K (coords l)) :
    perCopy h l f ∘ perCopy h l g = perCopy h l (f ∘ g) := by
  funext x
  apply by_copies
  intro j
  rw [Function.comp_apply,perCopy_read,perCopy_read,perCopy_read]
  rfl

end ThinMatmul.SpareCopies

namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader WindowShear SpareCopies
open WindowPower (Tuple power)
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
    (s : Setup l) (h : Nat)

theorem keep_linear : Linear s.keep := by
  constructor
  · intro x y; funext z
    cases e : (s.decision z).isSome <;> simp [keep,e,plus,AddCommMonoid.zero_add]
  · intro r x; funext z
    cases e : (s.decision z).isSome <;> simp [keep,e,SpareCopies.scale,Semiring.mul_zero]

def accepted : (t : Nat) → Tuple (Cells h (roots l)) t → Bool
  | 0,_ => true
  | t+1,z => (s.decision (unpack h (Stage.axis l) z.1).2).isSome && accepted t z.2

def mask (t : Nat) : Op K (Tuple (Cells h (roots l)) t) :=
  fun x z => if s.accepted h t z then x z else 0

theorem mask_eq (t : Nat) :
    s.mask h t = power (perCopy h (Stage.axis l) s.keep) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x z
    rw [power,← ih]
    let u := unpack h (Stage.axis l) z.1
    change (if (s.decision u.2).isSome && s.accepted h t z.2 then x z else 0) =
      (if (s.decision u.2).isSome then
        (if s.accepted h t z.2 then x (position h (Stage.axis l) u.1 u.2,z.2) else 0)
      else 0)
    rw [show position h (Stage.axis l) u.1 u.2 = z.1 from position_unpack (Stage.axis l) z.1]
    cases (s.decision u.2).isSome <;> simp
    rfl

theorem mask_product (r : s.control.Cuts) (t : Nat) :
    power (perCopy h (Stage.axis l) (Stage.original r.stages)) t ∘ s.mask h t =
      power (perCopy h (Stage.axis l) s.summed) t := by
  have linear : Linear (Stage.original r.stages) := by
    rw [r.correct]
    exact s.control.product_linear _
  rw [s.mask_eq,WindowPower.power_comp (slots h (roots l)) (perCopy_linear h _ linear)
    (perCopy_linear h _ s.keep_linear),perCopy_comp,s.simultaneous r]

end ThinMatmul.ReaderPolicy.Setup
