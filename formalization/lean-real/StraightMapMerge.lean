import StraightProjection

/-! Compiler on an ordered list of indices. Distinctness and comparison
of two pieces are unnecessary. List entries may carry functions. -/
namespace ThinMatmul.BatchBuilder
open IntegerGates GroupedRect GroupedRect.Combine IntegralList GroupedCopies
universe w
variable {d x y z u v : Nat} {J : Type w}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable (f : J → Piece (Target d x y z)) (C : ∀ j, Batch (f j).list u v)

def buildMap : (l : List J) → Batch (IntegralList.merge (l.map f)) u v
  | [] => empty
  | j::l => append (C j) (buildMap l) (f j).coefficient

def plainMap (l : List J) := lowerBatch (buildMap f C l)

variable (l : List J) (xCost yCost zCost L T O : Nat)
    (coef : ∀ j ∈ l, (f j).coefficient.natAbs ≤ 2^O)
    (ready : ∀ j ∈ l, Heights (C j) L T O ∧ (C j).first.cost ≤ xCost ∧
      (C j).right.cost ≤ yCost ∧ (C j).decode.cost ≤ zCost)

include coef ready in
theorem buildMap_spec :
    let E := buildMap f C l
    Heights E L T O ∧
      E.first.cost ≤ l.length*xCost + (l.length+1)*(u*v*(d*(x*y))) ∧
      E.right.cost ≤ l.length*yCost + (l.length+1)*(d*(y*z)) ∧
      E.decode.cost ≤ l.length*zCost + l.length*(4*(d*(x*z))) := by
  induction l with
  | nil =>
    obtain ⟨h,a,b,c⟩ := empty_spec (d:=d) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) L T O
    rw [buildMap]
    exact ⟨h,by simp [a,b,c]⟩
  | cons j l ih =>
    obtain ⟨ch,h₁,h₂,h₃⟩ := ready j List.mem_cons_self
    obtain ⟨dh,g₁,g₂,g₃⟩ := ih (fun a h => coef a (List.mem_cons_of_mem _ h))
      (fun a h => ready a (List.mem_cons_of_mem _ h))
    obtain ⟨eh,k₁,k₂,k₃⟩ := append_spec _ _ (f j).coefficient ch dh (coef j List.mem_cons_self)
    rw [buildMap]
    simp only [Nat.succ_mul,Nat.zero_mul] at g₁ g₂ g₃
    refine ⟨eh,Nat.le_trans k₁ ?_,Nat.le_trans k₂ ?_,Nat.le_trans k₃ ?_⟩ <;>
      simp only [List.length_cons,Nat.succ_mul,Nat.zero_mul] <;> omega

include coef ready in
theorem plainMap_spec :
    let E := plainMap f C l
    Plain E.first.gates ∧ Plain E.right.gates ∧ Plain E.decode.gates ∧
      E.first.cost ≤ (2*L+2)*(l.length*xCost + (l.length+1)*(u*v*(d*(x*y)))) ∧
      E.right.cost ≤ (2*T+2)*(l.length*yCost + (l.length+1)*(d*(y*z))) ∧
      E.decode.cost ≤ (2*O+2)*(l.length*zCost + l.length*(4*(d*(x*z)))) := by
  obtain ⟨h,a,b,c⟩ := buildMap_spec f C l xCost yCost zCost L T O coef ready
  obtain ⟨p,r,k,l₁,l₂,l₃⟩ := compileBatch _ h
  exact ⟨p,r,k,Nat.le_trans l₁ (Nat.mul_le_mul_left _ a),
    Nat.le_trans l₂ (Nat.mul_le_mul_left _ b),Nat.le_trans l₃ (Nat.mul_le_mul_left _ c)⟩

structure Program (d x y z u v : Nat) where
  A : Type
  [ring : Lean.Grind.CommRing A]
  a : Nat
  D : Copies.Coordinates Int A a
  r : Nat
  e : Nat
  F : ListForm A (Target d x y z) r e
  multiplier : Int
  correct : F.multiple D.embed multiplier
  coefficient : Int
  B : Batch F u v

namespace Program
attribute [instance] ring
variable (P : Program d x y z u v)

def part : Piece (Target d x y z) :=
  ⟨P.r*(P.a*P.a),P.e*P.a,P.F.project P.D,P.multiplier,P.coefficient,
    P.F.projection P.D P.correct⟩

def network : Batch P.part.list u v := project P.D P.B

def run (l : List (Program d x y z u v)) := plainMap part network l

end Program
end ThinMatmul.BatchBuilder
