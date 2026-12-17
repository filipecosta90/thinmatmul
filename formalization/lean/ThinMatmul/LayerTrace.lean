import ThinMatmul.LayerChain

/-!
# Sequences with partial coordinate changes

Missing entries mean zero. They can be folded into the input mask of
the following pass, so only passes count towards the number of stages.
Passive coordinates act as additional independent copies.
-/

namespace ThinMatmul.Layer
open Lean.Grind
universe u
variable {K : Type u} [Field K] {I J L Z : Type} {W P A : Nat}

def Pass.Small (a : Pass K I J) (W P A : Nat) :=
  a.d ≤ W ∧ a.p ≤ P ∧ a.enumeration.size * a.p^a.d ≤ A

inductive Trace (K : Type u) [Field K] (I : Type) : Type → Type (max u 1) where
  | start : Trace K I I
  | wire {J L : Type} (a : Trace K I J) (f : L → Option J) : Trace K I L
  | next {J L : Type} (a : Trace K I J) (b : Pass K J L) : Trace K I L

namespace Trace

def read (f : J → Option I) (v : I → K) (j : J) := ((f j).map v).getD 0

def eval : {J : Type} → Trace K I J → (I → K) → J → K
  | _, .start => id
  | _, .wire a f => read f ∘ eval a
  | _, .next a b => b.eval ∘ eval a

def count : {J : Type} → Trace K I J → Nat
  | _, .start => 0
  | _, .wire a _ => count a
  | _, .next a _ => count a + 1

def Small : {J : Type} → Trace K I J → Nat → Nat → Nat → Prop
  | _, .start, _, _, _ => True
  | _, .wire a _, W, P, A => Small a W P A
  | _, .next a b, W, P, A => Small a W P A ∧ b.Small W P A

def comp (a : Trace K I J) : {L : Type} → Trace K J L → Trace K I L
  | _, .start => a
  | _, .wire b f => .wire (comp a b) f
  | _, .next b p => .next (comp a b) p

theorem eval_comp (a : Trace K I J) (b : Trace K J L) (v : I → K) :
    (a.comp b).eval v = b.eval (a.eval v) := by
  induction b with
  | start => rfl
  | wire b f ih => rw [comp,eval,Function.comp_apply,ih]; rfl
  | next b p ih => rw [comp,eval,Function.comp_apply,ih]; rfl

theorem count_comp (a : Trace K I J) (b : Trace K J L) :
    (a.comp b).count = a.count + b.count := by
  induction b with
  | start => rfl
  | wire b f ih => exact ih
  | next b p ih => rw [comp,count,count,ih,Nat.add_assoc]

theorem small_comp (a : Trace K I J) (b : Trace K J L) :
    (a.comp b).Small W P A ↔ a.Small W P A ∧ b.Small W P A := by
  induction b with
  | start => simp [comp,Small]
  | wire b f ih => exact ih
  | next b p ih => rw [comp,Small,Small,ih,and_assoc]

theorem weaken (a : Trace K I J) {W' P' A' : Nat} (h : a.Small W P A)
    (hw : W ≤ W') (hp : P ≤ P') (ha : A ≤ A') : a.Small W' P' A' := by
  induction a with
  | start => exact True.intro
  | wire _ _ ih => exact ih h
  | next _ _ ih =>
    rw [Small] at h
    exact ⟨ih h.1,Nat.le_trans h.2.1 hw,Nat.le_trans h.2.2.1 hp,Nat.le_trans h.2.2.2 ha⟩

end Trace

variable [DecidableEq Z]

def Pass.passive (a : Pass K I J) (sched : Schedule Z) (base : Z) :
    Pass K (I × Z) (J × Z) where
  T := a.T × Z
  enumeration := a.enumeration.pair sched
  base := (a.base,base)
  p := a.p
  d := a.d
  m := a.m
  M := a.M
  place y := a.place y.1
  inj y := a.inj y.1
  keep y := a.keep y.1
  source y i := (a.source y.1 i,y.2)
  pick j := (((a.pick j.1).1,j.2),(a.pick j.1).2)

theorem Pass.small_passive (a : Pass K I J) (sched : Schedule Z) (base : Z)
    (h : a.Small W P A) : (a.passive sched base).Small W P (A*sched.size) := by
  refine ⟨h.1,h.2.1,?_⟩
  simp only [passive,Schedule.size_pair]
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ h.2.2

namespace Trace

def passive : {J : Type} → Trace K I J → Schedule Z → Z → Trace K (I × Z) (J × Z)
  | _, .start, _, _ => .start
  | _, .wire a f, sched, base =>
    .wire (passive a sched base) (fun y => (f y.1).map (·,y.2))
  | _, .next a b, sched, base => .next (passive a sched base) (b.passive sched base)

variable (a : Trace K I J) (sched : Schedule Z) (base : Z)

theorem eval_passive (v : I × Z → K) (j : J) (z : Z) :
    (a.passive sched base).eval v (j,z) = a.eval (fun i => v (i,z)) j := by
  induction a with
  | start => rfl
  | wire a f ih =>
    simp only [passive,eval,Function.comp_apply,read]
    cases f j <;> simp [ih]
  | next a b ih =>
    change b.eval (fun i => (a.passive sched base).eval v (i,z)) j =
      b.eval (a.eval (fun i => v (i,z))) j
    rw [funext ih]

theorem count_passive : (a.passive sched base).count = a.count := by
  induction a with
  | start => rfl
  | wire _ _ ih => exact ih
  | next _ _ ih => exact congrArg (·+1) ih

theorem small_passive (h : a.Small W P A) :
    (a.passive sched base).Small W P (A*sched.size) := by
  induction a with
  | start => exact True.intro
  | wire _ _ ih => exact ih h
  | next a b ih =>
    rw [Small] at h
    exact ⟨ih h.1,b.small_passive sched base h.2⟩

end Trace
end ThinMatmul.Layer
