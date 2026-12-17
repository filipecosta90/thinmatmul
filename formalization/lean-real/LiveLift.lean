import LiveAssign
import LiveLayers

/-! Extend a single physical operator coefficient by coefficient.
The extension commutes with each step, not only the final product. -/
namespace ThinMatmul.LiveChart
open IntegralAlgebra
open SpareCopies (Linear Op Vec plus scale)
open Panel (total_nil total_cons uniq)
open Lean.Grind (Semiring CommSemiring)
noncomputable section
open scoped Classical
variable {m : ℕ} {X : Type} (hm : 0 < m) (s : Schedule X)

def liftOp (T : Op (E m) X) : Op (K hm) X := fun v i =>
  Panel.total (uniq s.entries) fun j => (extension hm).h.map (T (Layer.delta j) i) * v j

theorem additive (f : X → K hm) (a : K hm) (l : List X) :
    Panel.total l (fun x => a * f x) = a * Panel.total l f := by
  induction l with
  | nil => simp only [total_nil,Lean.Grind.Semiring.mul_zero]
  | cons x l ih => rw [total_cons,total_cons,ih,Lean.Grind.Semiring.left_distrib]

theorem linear_lift (T : Op (E m) X) : Linear (liftOp hm s T) := by
  constructor
  · intro a b
    funext i
    simp only [liftOp,plus,Lean.Grind.Semiring.left_distrib,Panel.total_add]
  · intro a v
    funext i
    simp only [liftOp,scale]
    rw [← additive]
    apply Panel.total_congr
    intro j _
    rw [← Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm _ a,Lean.Grind.Semiring.mul_assoc]

def scalar (v : Vec (E m) X) : Vec (K hm) X := (extension hm).h.map ∘ v

theorem total_scalar (f : X → E m) (l : List X) :
    Panel.total l (scalar hm f) = (extension hm).h.map (Panel.total l f) := by
  induction l with
  | nil => exact (extension hm).h.zero.symm
  | cons x l ih => rw [total_cons,total_cons,(extension hm).h.add,ih]; rfl

theorem lift_apply (T : Op (E m) X) (lin : Linear T) (v : Vec (E m) X) :
    liftOp hm s T (scalar hm v) = scalar hm (T v) := by
  funext i
  have h : Window.Local T i s.entries := fun a b e =>
    congrArg (fun f => T f i) (funext fun j => e j (s.covers j))
  have e := total_scalar hm (fun j => T (Layer.delta j) i * v j) (uniq s.entries)
  rw [Window.row_sum T lin i s.entries h v] at e
  refine Eq.trans ?_ e
  apply Panel.total_congr
  exact fun _ _ => ((extension hm).h.mul _ _).symm

theorem lift_delta (T : Op (E m) X) (lin : Linear T) (x y : X) :
    liftOp hm s T (PackedBranch.Parallel.Physical.basis (some x)) y = (extension hm).h.map (T (Layer.delta x) y) := by
  have he : PackedBranch.Parallel.Physical.basis (some x) = scalar hm (Layer.delta x) := by
    funext z
    by_cases e : z = x
    · subst z; simp only [PackedBranch.Parallel.Physical.basis,Layer.delta,scalar,Function.comp_apply,ite_true,
        (extension hm).h.one]
    simp [PackedBranch.Parallel.Physical.basis,Layer.delta,scalar,e,Ne.symm e,(extension hm).h.zero]
  rw [he,lift_apply hm s T lin]
  rfl

theorem lift_word (ops : List (Op (E m) X)) (lin : ∀ T ∈ ops, Linear T) (v : Vec (E m) X) :
    Window.compose (ops.map (liftOp hm s)) (scalar hm v) =
      scalar hm (Window.compose ops v) := by
  induction ops with
  | nil => rfl
  | cons T ops ih =>
    rw [List.map_cons,Window.compose,Window.compose,Function.comp_apply,Function.comp_apply,
      ih (fun U h => lin U (List.mem_cons_of_mem _ h)),lift_apply hm s T (lin T List.mem_cons_self)]

end
end ThinMatmul.LiveChart
