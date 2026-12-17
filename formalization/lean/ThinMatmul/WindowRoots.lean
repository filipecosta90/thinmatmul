import ThinMatmul.WindowConjugate
import ThinMatmul.SpareTensor

/-!
# Cancellation on the untouched roots

Fix the current root and all fixed labels on the other roots. In this
coordinate chart a row has a local address i and an address j on the
other roots. Each earlier diagonal acts by D ⊗ B. Crucially B does not
depend on the digit now being changed. We prove the forward identity
directly, so no matrix on the other roots ever needs to be inverted.
-/
namespace ThinMatmul.Window
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies
universe u
variable {K : Type u} [CommRing K] {S : Type} {P Q : Nat}

structure Action (K : Type u) (S : Type) where
  diag : Op K S
  full : Op K S

def compose : List (Op K S) → Op K S
  | [] => id
  | a::as => a ∘ compose as

structure Chart (K : Type u) [CommRing K] (S : Type) (P Q : Nat) where
  X : Type
  I : X → Type
  J : Type
  labels : Schedule X
  parts : Parts I P
  eq : DecidableEq (Sigma I)
  locate : Sigma I × J → S
  move : Move K I Q

namespace Chart
variable (c : Chart K S P Q)

def Acts (f : Op K S) (g : Op K (Sigma c.I × c.J)) : Prop :=
  ∀ v, (f v) ∘ c.locate = g (v ∘ c.locate)

def Models (a : Action K S) : Prop :=
  c.Acts a.diag (kron (onParts c.move.diag).f id) ∧
  c.Acts a.full (kron c.move.apply id)

structure Factorization (f : Op K S) where
  D : Diagonal K c.I
  B : Op K c.J
  linear : Linear B
  acts : c.Acts f (kron (onParts D).f B)

def identity : c.Factorization id :=
  ⟨unit K c.I,id,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem combine {f g : Op K S} {d e : Op K (Sigma c.I)} {b r : Op K c.J}
    (hf : c.Acts f (kron d b)) (hg : c.Acts g (kron e r))
    (he : Linear e) (hb : Linear b) :
    c.Acts (f ∘ g) (kron (d ∘ e) (b ∘ r)) := by
  intro v
  rw [Function.comp_apply,hf,hg,← kron_comp he hb (c.parts.schedule c.labels)]
  rfl

def join {f g : Op K S} (x : c.Factorization f) (y : c.Factorization g) :
    c.Factorization (f ∘ g) :=
  ⟨after x.D y.D,x.B ∘ y.B,x.linear.comp y.linear,
   c.combine (d := (onParts x.D).f) (e := (onParts y.D).f) x.acts y.acts (onParts y.D).lf x.linear⟩

/-- It suffices to check one earlier diagonal at a time. -/
def accumulate : (h : List (Op K S)) → (∀ f ∈ h, c.Factorization f) →
    c.Factorization (compose h)
  | [], _ => c.identity
  | f::h, a => c.join (a f (by simp)) (accumulate h fun g hg => a g (List.mem_cons_of_mem _ hg))

theorem linear_move : Linear c.move.apply := by
  constructor
  · intro x y
    simp only [Move.apply,(onParts _).lf.add,c.move.linear.add]
    funext i
    simp only [plus]
    grind
  · intro k x
    simp only [Move.apply,(onParts _).lf.mul,c.move.linear.mul]
    funext i
    simp only [plus,scale]
    grind

def row {f : Op K S} (d : c.Factorization f) (i : Sigma c.I) (j : c.J) :
    Row K S (Q * P) :=
  letI := c.eq
  (c.move.correction c.parts d.D i).map (fun k => c.locate (k,j))

theorem cancel {a : Action K S} (ha : c.Models a) {f : Op K S} (d : c.Factorization f)
    (i : Sigma c.I) (j : c.J) (v : Vec K S) :
    (c.row d i j).eval (f (a.diag v)) = f (a.full v) (c.locate (i,j)) := by
  letI := c.eq
  have left := c.combine d.acts ha.1 (onParts _).lf d.linear v
  have right := c.combine d.acts ha.2 c.linear_move d.linear v
  let w := fun k => d.B (fun x => v (c.locate (k,x))) j
  have col : f (a.diag v) ∘ (fun k => c.locate (k,j)) =
      (onParts (after d.D c.move.diag)).f w :=
    funext fun k => congrFun left (k,j)
  rw [row,Row.eval_map,col]
  exact (congrFun (c.move.conjugate c.parts d.D w) i).trans (congrFun right (i,j)).symm

/-- Every extra edge retains the *entire* other-root address. -/
theorem source {f : Op K S} (d : c.Factorization f) (i : Sigma c.I) (j : c.J)
    (a : S × K) (ha : a ∈ (c.row d i j).extra) :
    ∃ k : Sigma c.I, k.1 ∈ c.move.near i.1 ∧ a.1 = c.locate (k,j) := by
  letI := c.eq
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨b.1,c.move.neighbour c.parts d.D i b hb,rfl⟩

end Chart
end ThinMatmul.Window
