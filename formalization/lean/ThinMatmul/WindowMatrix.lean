import ThinMatmul.WindowConjugate

/-!
# From entries of a reader matrix to a window move

Supply the partwise diagonal and inspect the nonzero entries of the
original matrix. Subtracting the diagonal leaves exactly the kind of
local map used in the sparse row construction.
-/
namespace ThinMatmul.Window
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies
universe u
variable {X : Type} {I : X → Type} {K : Type u} [CommRing K]
         {P Q : Nat} [DecidableEq (Sigma I)]

structure Matrix (K : Type u) [CommRing K] {X : Type} (I : X → Type)
    [DecidableEq (Sigma I)] (near : X → List X) where
  apply : Op K (Sigma I)
  linear : Linear apply
  D : Diagonal K I
  diagonal : ∀ s i : Sigma I, i.1 = s.1 → apply (delta i) s = (onParts D).f (delta i) s
  support : ∀ s i : Sigma I, apply (delta i) s ≠ 0 → i.1 = s.1 ∨ i.1 ∈ near s.1

namespace Matrix
variable {near : X → List X} (m : Matrix K I near)

def off (v : Vec K (Sigma I)) := minus (m.apply v) ((onParts m.D).f v)

theorem linear_off : Linear m.off := by
  constructor
  · intro x y
    simp only [off,m.linear.add,(onParts _).lf.add]
    funext i
    simp only [minus,plus]
    grind
  · intro a x
    simp only [off,m.linear.mul,(onParts _).lf.mul]
    funext i
    simp only [minus,scale]
    grind

theorem support_off (s i : Sigma I) (nz : m.off (delta i) s ≠ 0) :
    i.1 ∈ near s.1 := by
  simp only [off,minus] at nz
  by_cases e : i.1 = s.1
  · rw [m.diagonal s i e] at nz
    grind
  have outside : part (delta (K := K) i) s.1 = (fun _ => 0) := by
    funext j
    apply ite_eq_right
    intro h
    have a := congrArg Sigma.fst h.symm
    exact e a
  have zero : (onParts m.D).f (delta i) s = 0 := by
    change (m.D s.1).f (part (delta i) s.1) s.2 = 0
    rw [outside,(m.D s.1).lf.zero]
  rw [zero] at nz
  exact (m.support s i (by grind)).resolve_left e

theorem reads (labels : Schedule X) (p : Parts I P) : Depends m.off near := by
  intro v w x agree
  funext i
  apply local_of_entries (p.schedule labels) m.off m.linear_off ⟨x,i⟩ (p.slots (near x))
    (fun j nz => (p.mem _ _).mpr (m.support_off _ j nz))
  intro j hj
  exact congrFun (agree j.1 ((p.mem _ _).mp hj)) j.2

def move (labels : Schedule X) (p : Parts I P) (bound : ∀ x, (near x).length ≤ Q) :
    Move K I Q :=
  ⟨m.D,m.off,m.linear_off,near,bound,m.reads labels p⟩

theorem exact_apply (labels : Schedule X) (p : Parts I P) (bound : ∀ x, (near x).length ≤ Q) :
    (m.move labels p bound).apply = m.apply := by
  funext v s
  simp only [Move.apply,move,plus,off,minus]
  grind

end Matrix
end ThinMatmul.Window
