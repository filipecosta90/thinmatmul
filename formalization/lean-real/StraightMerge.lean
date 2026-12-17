import StraightAppend
import StraightEmit

/-! Combining supplied integer networks into a single plain network per
leg. Only the integer programs and coefficients feed the construction.
Their height and cost bounds are needed for the analysis. -/
namespace ThinMatmul.BatchBuilder
open IntegerGates GroupedRect GroupedRect.Combine IntegralList GroupedCopies
variable {d x y z u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

abbrev Parts (d x y z : Nat) := List (Piece (Target d x y z))

def build : (ps : Parts d x y z) → (∀ p ∈ ps, Batch p.list u v) →
    Batch (IntegralList.merge ps) u v
  | [], _ => empty
  | p::ps, C => append (C p List.mem_cons_self)
    (build ps (fun i h => C i (List.mem_cons_of_mem p h))) p.coefficient

def plain (ps : Parts d x y z) (C : ∀ p ∈ ps, Batch p.list u v) :=
  lowerBatch (build ps C)

section
variable (ps : Parts d x y z) (C : ∀ p ∈ ps, Batch p.list u v)
    (first right decode : Piece (Target d x y z) → Nat)
    (l t o : Nat) (coefficient : ∀ p ∈ ps, p.coefficient.natAbs ≤ 2^o)
    (ready : ∀ p h, Heights (C p h) l t o ∧ (C p h).first.cost ≤ first p ∧
      (C p h).right.cost ≤ right p ∧ (C p h).decode.cost ≤ decode p)

include coefficient ready in
theorem build_spec :
    let E := build ps C
    Heights E l t o ∧
      E.first.cost ≤ (ps.map first).sum + (ps.length+1)*(u*v*(d*(x*y))) ∧
      E.right.cost ≤ (ps.map right).sum + (ps.length+1)*(d*(y*z)) ∧
      E.decode.cost ≤ (ps.map decode).sum + ps.length*(4*(d*(x*z))) := by
  induction ps with
  | nil =>
    obtain ⟨h,a,b,c⟩ := empty_spec (d:=d) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) l t o
    rw [build]
    exact ⟨h,by simp [a,b,c]⟩
  | cons p ps ih =>
    obtain ⟨ch,h₁,h₂,h₃⟩ := ready p List.mem_cons_self
    obtain ⟨dh,g₁,g₂,g₃⟩ := ih (fun i h => C i (List.mem_cons_of_mem _ h))
      (fun a h => coefficient a (List.mem_cons_of_mem _ h))
      (fun a h => ready a (List.mem_cons_of_mem _ h))
    obtain ⟨eh,k₁,k₂,k₃⟩ := append_spec _ _ p.coefficient ch dh (coefficient p List.mem_cons_self)
    rw [build]
    simp only [Nat.succ_mul,Nat.zero_mul] at g₁ g₂ g₃
    refine ⟨eh,Nat.le_trans k₁ ?_,Nat.le_trans k₂ ?_,Nat.le_trans k₃ ?_⟩ <;>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.zero_mul] <;> omega

include coefficient ready in
theorem plain_spec :
    let E := plain ps C
    Plain E.first.gates ∧ Plain E.right.gates ∧ Plain E.decode.gates ∧
      E.first.cost ≤ (2*l+2)*((ps.map first).sum + (ps.length+1)*(u*v*(d*(x*y)))) ∧
      E.right.cost ≤ (2*t+2)*((ps.map right).sum + (ps.length+1)*(d*(y*z))) ∧
      E.decode.cost ≤ (2*o+2)*((ps.map decode).sum + ps.length*(4*(d*(x*z)))) := by
  obtain ⟨h,a,b,c⟩ := build_spec ps C first right decode l t o coefficient ready
  obtain ⟨f,r,k,l₁,l₂,l₃⟩ := compileBatch _ h
  exact ⟨f,r,k,Nat.le_trans l₁ (Nat.mul_le_mul_left _ a),
    Nat.le_trans l₂ (Nat.mul_le_mul_left _ b),Nat.le_trans l₃ (Nat.mul_le_mul_left _ c)⟩

open Straight

def encode := Emit.lower (plain ps C).first
def vector := Emit.lower (plain ps C).right
def receive := Emit.lower (plain ps C).decode

include coefficient ready in
theorem signed_spec :
    (encode ps C).eval = (build ps C).first.eval ∧
    (vector ps C).eval = (build ps C).right.eval ∧
    (receive ps C).eval = (build ps C).decode.eval ∧
    (encode ps C).gates.length ≤ (2*l+2)*((ps.map first).sum + (ps.length+1)*(u*v*(d*(x*y)))) ∧
    (vector ps C).gates.length ≤ (2*t+2)*((ps.map right).sum + (ps.length+1)*(d*(y*z))) ∧
    (receive ps C).gates.length ≤ (2*o+2)*((ps.map decode).sum + ps.length*(4*(d*(x*z)))) := by
  obtain ⟨f,r,k,a,b,c⟩ := plain_spec ps C first right decode l t o coefficient ready
  obtain ⟨q₁,e₁⟩ := Emit.lower_spec (plain ps C).first f
  obtain ⟨q₂,e₂⟩ := Emit.lower_spec (plain ps C).right r
  obtain ⟨q₃,e₃⟩ := Emit.lower_spec (plain ps C).decode k
  exact ⟨e₁.trans (IntegerGates.eval _), e₂.trans (IntegerGates.eval _),
    e₃.trans (IntegerGates.eval _), Nat.le_trans (Nat.le_of_eq q₁) a,
    Nat.le_trans (Nat.le_of_eq q₂) b,Nat.le_trans (Nat.le_of_eq q₃) c⟩
end

def compile (ps : Parts d x y z) (first right decode : Piece (Target d x y z) → Nat)
    (l t o : Nat) (coefficient : ∀ p ∈ ps, p.coefficient.natAbs ≤ 2^o)
    (ready : ∀ p ∈ ps, {C : Batch p.list u v // Heights C l t o ∧
      C.first.cost ≤ first p ∧ C.right.cost ≤ right p ∧ C.decode.cost ≤ decode p}) :
    {C : Batch (IntegralList.merge ps) u v //
      Plain C.first.gates ∧ Plain C.right.gates ∧ Plain C.decode.gates ∧
      C.first.cost ≤ (2*l+2)*((ps.map first).sum + (ps.length+1)*(u*v*(d*(x*y)))) ∧
      C.right.cost ≤ (2*t+2)*((ps.map right).sum + (ps.length+1)*(d*(y*z))) ∧
      C.decode.cost ≤ (2*o+2)*((ps.map decode).sum + ps.length*(4*(d*(x*z))))} :=
  ⟨plain ps (fun p h => (ready p h).val),plain_spec ps _ first right decode l t o coefficient
    (fun p h => (ready p h).property)⟩

end ThinMatmul.BatchBuilder
