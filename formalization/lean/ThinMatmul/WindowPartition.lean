import ThinMatmul.WindowTick

/-!
# Running separate residue classes on one physical space

A partition need not have equally sized fibers. For instance, two
residue classes modulo the same shift can have different numbers of
monomials. A step on each class gives a single step of unchanged
fan-in on the original space.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind Layer
universe u
variable {K : Type u} {X S : Type} {I : X → Type} {P : Nat}

structure Partition (S : Type) {X : Type} (I : X → Type) where
  put : (x : X) → I x → S
  get : S → Sigma I
  left : ∀ x i, get (put x i) = ⟨x,i⟩
  right : ∀ s, put (get s).1 (get s).2 = s

namespace Partition
variable (p : Partition S I)

def onRows {A : Type _} (f : ∀ x, I x → A) (s : S) : A := f (p.get s).1 (p.get s).2

def step (F : ∀ x, Step K (I x) P) (s : S) : Row K S P :=
  let a := p.get s
  (F a.1 a.2).map (p.put a.1)

theorem step_at (F : ∀ x, Step K (I x) P) (x : X) (i : I x) :
    p.step F (p.put x i) = (F x i).map (p.put x) := by rw [step,p.left]

theorem eval [CommRing K] (F : ∀ x, Step K (I x) P) (v : S → K) (x : X) :
    applyStep (p.step F) v ∘ p.put x = applyStep (F x) (v ∘ p.put x) := by
  funext i
  simp only [Function.comp_apply,applyStep,step_at,Row.eval_map]

variable [CommRing K]

theorem parallel (fs : List (∀ x, Step K (I x) P)) (v : S → K) (x : X) :
    run (fs.map p.step) v ∘ p.put x = run (fs.map (fun f => f x)) (v ∘ p.put x) := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    change run (fs.map p.step) (applyStep (p.step f) v) ∘ p.put x =
      run (fs.map (fun f => f x)) (applyStep (f x) (v ∘ p.put x))
    rw [ih,p.eval]

theorem all_slots {Q : S → Prop} (h : ∀ x i, Q (p.put x i)) : ∀ s, Q s :=
  fun s => (p.right s) ▸ h _ _

end Partition
end ThinMatmul.WindowPower
