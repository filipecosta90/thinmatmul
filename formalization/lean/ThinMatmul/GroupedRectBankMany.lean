import ThinMatmul.GroupedRectBank

/-! Sequentially retaining the results of a list of calls. -/
namespace ThinMatmul.GroupedRect.Bank
open Lean.Grind Transpose ScanCircuit PacketRecovery
universe w v
variable {K : Type w} [CommRing K] {I J L O : Type} (A : Bank K I)

theorem many {J : Type v} (l : List J) (W : J → Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B, A.Keeps B → B.Builds (2*W j)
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
    (one : ∀ j ∈ l, ∀ B, A.Keeps B → B.Builds (2*W)
      (fun D => ∀ o, D.Has (fun x => Y x j o))) :
    A.Builds (2*(l.length*W))
      (fun D => ∀ j ∈ l, ∀ o, D.Has (fun x => Y x j o)) := by
  simpa only [List.map_const',List.sum_replicate_nat] using A.many l (fun _ => W) Y one

theorem calls (l : List J) (D : Network K L O) (X : (I → K) → J → L → K)
    (ins : ∀ j ∈ l, ∀ i, A.Has (fun x => X x j i)) :
    A.Builds (2*(l.length*D.cost))
      (fun B => ∀ j ∈ l, ∀ o, B.Has (fun x => D.eval (X x j) o)) := by
  apply repeatCalls A l D.cost (fun x j => D.eval (X x j))
  intro j hj B ab
  obtain ⟨E,h,be,e⟩ := B.call D (fun x => X x j) (fun i => ab _ (ins j hj i))
  exact ⟨E,by omega,be,e⟩

def add (K : Type w) : Network K Bool Unit where
  Reg := Unit
  eqReg := inferInstance
  regs := Dense.one
  distinct := by simp [Dense.one]
  inputs := Schedule.bits
  outputs := Dense.one
  inDistinct := by decide
  outDistinct := by simp [Dense.one]
  input _ := ()
  output _ := ()
  gates := []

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

end ThinMatmul.GroupedRect.Bank
