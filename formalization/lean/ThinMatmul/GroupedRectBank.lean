import ThinMatmul.GroupedRectLink
import ThinMatmul.UnpaddedTable

/-! A bank of already computed linear forms. Appending a network
retains all old registers and charges only the appended network. -/
namespace ThinMatmul.GroupedRect.Bank
open Lean.Grind Transpose Link
universe w
variable {K : Type w} [CommRing K] {I J O T : Type}

def ports (C : Network K I O) (s : Schedule J) (nd : s.entries.Nodup) (f : J → O) :
    Network K I J := { C with outputs := s, outDistinct := nd, output := C.output ∘ f }

variable (C : Network K I O) (D : Network K J T) (f : J → O)

def graft : Network K I (O ⊕ T) :=
  { link (ports C D.inputs D.inDistinct f) D with
    outputs := C.outputs.either D.outputs
    outDistinct := Dense.distinct_sum _ _ C.outDistinct D.outDistinct
    output := Sum.elim (Sum.inl ∘ C.output) (Sum.inr ∘ D.output) }

omit [CommRing K] in
theorem graft_cost : (graft C D f).cost = C.cost + D.cost :=
  Link.cost (ports C D.inputs D.inDistinct f) D

theorem fresh (x : I → K) (t : T) :
    (graft C D f).eval x (.inr t) = D.eval (C.eval x ∘ f) t :=
  congrFun (Link.eval (ports C D.inputs D.inDistinct f) D x) t

theorem old (x : I → K) (o : O) :
    (graft C D f).eval x (.inl o) = C.eval x o := by
  letI := C.eqReg
  letI := D.eqReg
  let a : C.Reg → C.Reg ⊕ D.Reg := Sum.inl
  let v := scatter (a ∘ C.input) x C.inputs.entries
  have left : v ∘ a = scatter C.input x C.inputs.entries := by
    funext j
    rw [Function.comp_apply,show v = scatter (a ∘ C.input) x C.inputs.entries by rfl,
      scatter_at (C.regs.either D.regs) (graft C D f).distinct,scatter_at _ C.distinct]
    simp [MultiTensor.delta,a]
  have first := move_run a (by intros; simp [a]) v C.gates
  rw [left] at first
  have skip (l : List J) (u : C.Reg ⊕ D.Reg → K) :
      ((l.map (bridge (C.output ∘ f) D.input)).foldl Gate.run u) (.inl (C.output o)) =
        u (.inl (C.output o)) := by
    induction l generalizing u with
    | nil => rfl
    | cons j l ih => rw [List.map_cons,List.foldl_cons,ih]; simp [bridge,Gate.run,put]
  simp only [Network.eval,graft,link,ports,List.foldl_append,Sum.elim_inl,Function.comp_apply]
  erw [move_fixed Sum.inr (Sum.inl (C.output o)) (by intro; simp),skip]
  exact congrFun first (C.output o)

end ThinMatmul.GroupedRect.Bank

namespace ThinMatmul.GroupedRect
open Lean.Grind Transpose ScanCircuit
universe w
variable {K : Type w} [CommRing K] {I J O : Type}

structure Bank (K : Type w) [CommRing K] (I : Type) where
  O : Type
  N : Network K I O
  zero : ∃ o, ∀ x, N.eval x o = 0

namespace Bank
variable (A B : Bank K I)

def Has (f : (I → K) → K) := ∃ o, ∀ x, A.N.eval x o = f x
def Keeps := ∀ f, A.Has f → B.Has f
def Builds (W : Nat) (P : Bank K I → Prop) :=
  ∃ B : Bank K I, B.N.cost ≤ A.N.cost + W ∧ A.Keeps B ∧ P B

theorem nil : A.Has (fun _ => 0) := A.zero
theorem self : A.Keeps A := fun _ h => h
theorem thenKeep {A B C : Bank K I} (f : A.Keeps B) (g : B.Keeps C) : A.Keeps C :=
  fun _ h => g _ (f _ h)

theorem call (D : Network K J O) (X : (I → K) → J → K)
    (ins : ∀ j, A.Has (fun x => X x j)) :
    A.Builds D.cost (fun B => ∀ o, B.Has (fun x => D.eval (X x) o)) := by
  let f := fun j => Classical.choose (ins j)
  obtain ⟨z,hz⟩ := A.zero
  let B : Bank K I := ⟨_,graft A.N D f,⟨.inl z,fun x => (old ..).trans (hz x)⟩⟩
  refine ⟨B,Nat.le_of_eq (graft_cost ..),?_,?_⟩
  · rintro g ⟨o,ho⟩
    exact ⟨.inl o,fun x => (old ..).trans (ho x)⟩
  · intro o
    refine ⟨.inr o,fun x => (fresh ..).trans ?_⟩
    exact congrArg (fun y => D.eval y o) (funext fun j => Classical.choose_spec (ins j) x)

variable {A}
theorem finish (s : Schedule O) (nd : s.entries.Nodup) (Y : (I → K) → O → K)
    (out : ∀ o, A.Has (fun x => Y x o)) :
    ∃ N : Network K I O, N.cost = A.N.cost ∧ N.eval = Y :=
  ⟨ports A.N s nd (fun o => Classical.choose (out o)),rfl,
    funext fun x => funext fun o => Classical.choose_spec (out o) x⟩

variable [DecidableEq I] (K : Type w) [CommRing K]
def start (s : Schedule I) (nd : s.entries.Nodup) : Bank K I :=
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
    simp [MultiTensor.delta,Semiring.mul_zero,sumOn_zero]⟩⟩

theorem initial (s : Schedule I) (nd : s.entries.Nodup) (i : I) :
    (start K s nd).Has (fun x => x i) := by
  refine ⟨.inl i,fun x => ?_⟩
  change scatter (fun i => Sum.inl (β := Unit) i) x s.entries (.inl i) = x i
  rw [scatter_at (s.either Dense.one) (start K s nd).N.distinct]
  refine Eq.trans ?_ (MultiTensor.pick _ nd i (s.covers _) x)
  apply MultiTensor.congr_sum
  intro j _
  rw [CommSemiring.mul_comm]
  simp [MultiTensor.delta]

theorem start_cost (s : Schedule I) (nd : s.entries.Nodup) :
    (start K s nd).N.cost = s.size := rfl

end Bank
end ThinMatmul.GroupedRect
