import ThinMatmul.BoundedFirst

/-! Supply a register address with each known linear form. All choices of
addresses are data, including the copy of a wire kept across a graft. -/
namespace ThinMatmul.Addressed
open Lean.Grind Transpose ScanCircuit GroupedRect PacketRecovery BoundedBank
universe w v
variable {K : Type w} {ok : K → Prop} {I J O T R S L : Type} [CommRing K]

structure Safe (ok : K → Prop) (I : Type) where
  O : Type
  N : Network K I O
  zero : {o // ∀ x, N.eval x o = 0}
  clean : Allowed ok N.gates

namespace Safe
open Bank (add)
variable (A B : Safe ok I)

def Has (f : (I → K) → K) := {o // ∀ x, A.N.eval x o = f x}
def Keeps := ∀ f, A.Has f → B.Has f

structure Builds (W : Nat) (P : Safe ok I → Type) where
  dest : Safe ok I
  cost : dest.N.cost ≤ A.N.cost + W
  saves : A.Keeps dest
  result : P dest

def nil : A.Has (fun _ => 0) := A.zero
def self : A.Keeps A := fun _ h => h
def thenKeep {A B C : Safe ok I} (f : A.Keeps B) (g : B.Keeps C) : A.Keeps C :=
  fun _ h => g _ (f _ h)

def call (D : Network K J O) (X : (I → K) → J → K)
    (ins : ∀ j, A.Has (fun x => X x j)) (safe : Allowed ok D.gates) :
    A.Builds D.cost (fun B => ∀ o, B.Has (fun x => D.eval (X x) o)) := by
  let f := fun j => (ins j).val
  obtain ⟨z,hz⟩ := A.zero
  let B : Safe ok I := ⟨_,Bank.graft A.N D f,⟨.inl z,fun x =>
      (Bank.old ..).trans (hz x)⟩,BoundedBank.graft _ _ _ A.clean safe⟩
  refine ⟨B,Nat.le_of_eq (Bank.graft_cost ..),?_,?_⟩
  · rintro g ⟨o,ho⟩
    exact ⟨.inl o,fun x => (Bank.old ..).trans (ho x)⟩
  · intro o
    refine ⟨.inr o,fun x => (Bank.fresh ..).trans ?_⟩
    exact congrArg (fun y => D.eval y o) (funext fun j => (ins j).property x)

def start [DecidableEq I] (ok : K → Prop) (s : Schedule I) (nd : s.entries.Nodup) : Safe ok I :=
  let t := Dense.one
  let h : t.entries.Nodup := by simp [t,Dense.one]
  let N : Network K I (I ⊕ Unit) :=
    { Reg := I ⊕ Unit, eqReg := inferInstance, regs := s.either t
      distinct := Dense.distinct_sum _ _ nd h, inputs := s, outputs := s.either t
      inDistinct := nd, outDistinct := Dense.distinct_sum _ _ nd h
      input := Sum.inl, output := id, gates := [] }
  ⟨_,N,⟨.inr (),fun x => by
    change scatter (fun i => Sum.inl (β := Unit) i) x s.entries (.inr ()) = 0
    rw [scatter_at (s.either t) N.distinct]
    simp [MultiTensor.delta,Semiring.mul_zero,sumOn_zero]⟩, fun _ _ h => False.elim (List.not_mem_nil h)⟩

def initial [DecidableEq I] (ok : K → Prop) (s : Schedule I) (nd : s.entries.Nodup) (i : I) :
    (start ok s nd).Has (fun x => x i) := by
  refine ⟨.inl i,fun x => ?_⟩
  change scatter (fun i => Sum.inl (β := Unit) i) x s.entries (.inl i) = x i
  rw [scatter_at (s.either Dense.one) (start ok s nd).N.distinct]
  refine Eq.trans ?_ (MultiTensor.pick _ nd i (s.covers _) x)
  apply MultiTensor.congr_sum
  intro j _
  rw [CommSemiring.mul_comm]
  simp [MultiTensor.delta]

def finish (s : Schedule O) (nd : s.entries.Nodup) (Y : (I → K) → O → K)
    (out : ∀ o, A.Has (fun x => Y x o)) :
    {N : Network K I O // N.cost = A.N.cost ∧ N.eval = Y ∧ Allowed ok N.gates} :=
  ⟨Bank.ports A.N s nd (fun o => (out o).val),rfl,
    funext fun x => funext fun o => (out o).property x,A.clean⟩

end Safe
end ThinMatmul.Addressed
