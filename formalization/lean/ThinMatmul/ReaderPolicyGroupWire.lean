import ThinMatmul.ReaderPolicyBudgetLink
import ThinMatmul.WindowScanRead

/-!
# Tensor powers of a selection from the incoming array

A selected output either vanishes identically or copies a single
source entry. That property permits interchanging the selection
with the linear operation on the other tensor factors, even when
the raw addressing type has no finite enumeration.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind SpareCopies WindowPower
universe u
variable {K : Type u} [CommRing K] {S T U V : Type}

def Selects (f : Vec K S → Vec K T) :=
  ∀ j, (∀ x, f x j = 0) ∨ ∃ i, ∀ x, f x j = x i

namespace Selects
variable {f : Vec K S → Vec K T}

theorem linear (hf : Selects f) : Linear f := by
  constructor
  · intro x y; funext j
    rcases hf j with h|⟨i,h⟩
    · simp [plus,h,AddCommMonoid.zero_add]
    · simp [plus,h]
  · intro a x; funext j
    rcases hf j with h|⟨i,h⟩
    · simp [scale,h,Semiring.mul_zero]
    · simp [scale,h]

theorem wire (hf : Selects f) : ∃ w : Layer.Wire K S T, Layer.Wire.eval w = f := by
  have each (j : T) : ∃ r : Option (S × K), ∀ x : Vec K S,
      (r.elim 0 (fun e => e.2 * x e.1)) = f x j := by
    rcases hf j with h|⟨i,h⟩
    · exact ⟨none,fun x => (h x).symm⟩
    · exact ⟨some (i,1),fun x => (Semiring.one_mul _).trans (h x).symm⟩
  let w := fun j => Classical.choose (each j)
  refine ⟨w,?_⟩
  funext x j
  have e := Classical.choose_spec (each j) x
  change (w j).elim _ _ = _ at e
  unfold Layer.Wire.eval
  cases h : w j <;> rw [h] at e <;> exact e

theorem comp {g : Vec K T → Vec K U} (hg : Selects g) (hf : Selects f) :
    Selects (g ∘ f) := by
  intro j
  rcases hg j with h|⟨i,h⟩
  · exact .inl fun x => h (f x)
  · rcases hf i with h'|⟨k,h'⟩
    · exact .inl fun x => (h _).trans (h' x)
    · exact .inr ⟨k,fun x => (h _).trans (h' x)⟩

theorem product {g : Vec K U → Vec K V} (hf : Selects f) (hg : Selects g) :
    Selects (kron f g) := by
  rintro ⟨i,j⟩
  unfold kron
  rcases hf i with h|⟨m,h⟩
  · exact .inl fun x => h _
  · rcases hg j with h'|⟨n,h'⟩
    · exact .inl fun x => (h _).trans (h' _)
    · exact .inr ⟨(m,n),fun x => (h _).trans (h' _)⟩

theorem lifted (hf : Selects f) (t : Nat) : Selects (liftMap f t) := by
  induction t with
  | zero => exact fun j => .inr ⟨j,fun _ => rfl⟩
  | succ t ih => exact hf.product ih

theorem lifted_comp {g : Op K T} (hf : Selects f) (hg : Linear g) (t : Nat) :
    power g t ∘ liftMap f t = liftMap (g ∘ f) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [power,liftMap,liftMap]
    have exchange : kron g (power g t) ∘ kron f (liftMap f t) =
        kron (g ∘ f) (power g t ∘ liftMap f t) := by
      funext x z
      unfold kron
      simp only [Function.comp_apply]
      apply congrArg (fun w => g w z.1)
      funext m
      rcases hf m with h|⟨i,h⟩
      · simp only [h,(power_linear hg t).zero]
      · simp only [h]
    exact exchange.trans (congrArg (kron (g ∘ f)) ih)

theorem padded (h : Nat) (l : List (Factor K)) : Selects (axes (padding h) l) := by
  induction l with
  | nil => exact fun j => .inr ⟨j,fun _ => rfl⟩
  | cons a l ih =>
    apply product _ ih
    intro z
    by_cases lt : z.1.val < h
    · exact .inr ⟨(⟨z.1.val,lt⟩,z.2),fun v => dite_eq_left lt⟩
    · exact .inl fun v => dite_eq_right lt

end Selects
end ThinMatmul.ReaderPolicy
