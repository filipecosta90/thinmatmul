import ThinMatmul.BoundedBank

/-! Appending a network inserts only scatter additions. Carry an
invariant on the scalar gates in every accumulated bank. -/
namespace ThinMatmul.BoundedBank
open Lean.Grind Transpose ScanCircuit GroupedRect PacketRecovery
universe w v
variable {K : Type w} {ok : K → Prop} {I J O T R S L : Type}

theorem graft (C : Network K I O) (D : Network K J T) (f : J → O)
    (hc : Allowed ok C.gates) (hd : Allowed ok D.gates) :
    Allowed ok (Bank.graft C D f).gates :=
  link (Bank.ports C D.inputs D.inDistinct f) D hc hd

variable [CommRing K]

structure Safe (ok : K → Prop) (I : Type) extends Bank K I where
  clean : Allowed ok toBank.N.gates

namespace Safe
open Bank (thenKeep add)
variable (A : Safe ok I)

def Builds (W : Nat) (P : Safe ok I → Prop) :=
  ∃ B : Safe ok I, B.N.cost ≤ A.N.cost + W ∧ A.Keeps B.toBank ∧ P B

theorem call (D : Network K J O) (X : (I → K) → J → K)
    (ins : ∀ j, A.Has (fun x => X x j)) (safe : Allowed ok D.gates) :
    A.Builds D.cost (fun B => ∀ o, B.Has (fun x => D.eval (X x) o)) := by
  let f := fun j => Classical.choose (ins j)
  obtain ⟨z,hz⟩ := A.zero
  let B : Safe ok I := ⟨⟨_,Bank.graft A.N D f,⟨.inl z,fun x =>
      (Bank.old ..).trans (hz x)⟩⟩,BoundedBank.graft _ _ _ A.clean safe⟩
  refine ⟨B,Nat.le_of_eq (Bank.graft_cost ..),?_,?_⟩
  · rintro g ⟨o,ho⟩
    exact ⟨.inl o,fun x => (Bank.old ..).trans (ho x)⟩
  · intro o
    refine ⟨.inr o,fun x => (Bank.fresh ..).trans ?_⟩
    exact congrArg (fun y => D.eval y o) (funext fun j => Classical.choose_spec (ins j) x)

def start [DecidableEq I] (ok : K → Prop) (s : Schedule I) (nd : s.entries.Nodup) :
    Safe ok I := ⟨Bank.start K s nd,fun _ _ h => False.elim (List.not_mem_nil h)⟩

theorem finish (s : Schedule O) (nd : s.entries.Nodup) (Y : (I → K) → O → K)
    (out : ∀ o, A.Has (fun x => Y x o)) :
    ∃ N : Network K I O, N.cost = A.N.cost ∧ N.eval = Y ∧ Allowed ok N.gates :=
  ⟨Bank.ports A.N s nd (fun o => Classical.choose (out o)),rfl,
    funext fun x => funext fun o => Classical.choose_spec (out o) x,A.clean⟩

theorem many {J : Type v} (l : List J) (W : J → Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B.toBank → B.Builds (2*W j)
      (fun D => ∀ o, D.Has (fun x => Y x j o))) :
    A.Builds (2*(l.map W).sum)
      (fun D => ∀ j ∈ l, ∀ o, D.Has (fun x => Y x j o)) := by
  induction l generalizing A with
  | nil => exact ⟨A,by simp,A.self,by simp⟩
  | cons j l ih =>
    obtain ⟨B,hb,ab,b⟩ := one j List.mem_cons_self A A.self
    obtain ⟨D,hd,bd,d⟩ := ih B (fun i hi C bc =>
      one i (List.mem_cons_of_mem _ hi) C (thenKeep ab bc))
    refine ⟨D,?_,thenKeep ab bd,?_⟩
    · rw [List.map_cons,List.sum_cons,Nat.mul_add]; omega
    · intro i hi o
      rcases List.mem_cons.mp hi with h | h
      · subst i; exact bd _ (b o)
      · exact d i h o

theorem repeatCalls (l : List J) (W : Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B.toBank → B.Builds (2*W)
      (fun D => ∀ o, D.Has (fun x => Y x j o))) :
    A.Builds (2*(l.length*W))
      (fun D => ∀ j ∈ l, ∀ o, D.Has (fun x => Y x j o)) := by
  simpa only [List.map_const',List.sum_replicate_nat] using A.many l (fun _ => W) Y one

theorem calls (l : List J) (D : Network K L O) (X : (I → K) → J → L → K)
    (ins : ∀ j ∈ l, ∀ i, A.Has (fun x => X x j i)) (safe : Allowed ok D.gates) :
    A.Builds (2*(l.length*D.cost))
      (fun B => ∀ j ∈ l, ∀ o, B.Has (fun x => D.eval (X x j) o)) := by
  apply repeatCalls A l D.cost (fun x j => D.eval (X x j))
  intro j hj B ab
  obtain ⟨E,h,be,e⟩ := B.call D (fun x => X x j) (fun i => ab _ (ins j hj i)) safe
  exact ⟨E,by omega,be,e⟩

theorem adder (c : Adder J L) (X : (I → K) → L → K)
    (ins : ∀ i, A.Has (fun x => X x i)) :
    A.Builds (2*c.cost) (fun B => ∀ j, B.Has (fun x => c.eval (X x) j)) := by
  induction c generalizing A with
  | finish o =>
    refine ⟨A,Nat.le_add_right ..,A.self,?_⟩
    intro j
    cases h : o j <;> simp only [Adder.eval,h,Option.elim]
    · exact A.nil
    · exact ins _
  | step i j c ih =>
    let Y := fun x (b : Bool) => if b then X x j else X x i
    have ready (b : Bool) : A.Has (fun x => Y x b) := by
      cases b
      · exact ins i
      · exact ins j
    obtain ⟨B,hb,ab,b⟩ := A.call (add K) Y ready
      (fun _ _ h => False.elim (List.not_mem_nil h))
    let Z x := Adder.push (X x) (X x i + X x j)
    have hit (h : Option _) : B.Has (fun x => Z x h) := by
      cases h with
      | some i => exact ab _ (ins i)
      | none =>
        have sum : (fun x => (add K).eval (Y x) ()) = (fun x => X x i + X x j) := by
          funext x
          change 0 + X x i + X x j = _
          rw [AddCommMonoid.zero_add]
        have y := b ()
        rw [sum] at y
        exact y
    obtain ⟨D,hd,bd,d⟩ := ih B Z hit
    change B.N.cost ≤ A.N.cost + 2 at hb
    refine ⟨D,?_,thenKeep ab bd,d⟩
    rw [Adder.cost]
    omega

end Safe
end ThinMatmul.BoundedBank
