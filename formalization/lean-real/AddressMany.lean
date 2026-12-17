import AddressBank
namespace ThinMatmul.Addressed.Safe
open Lean.Grind Transpose ScanCircuit GroupedRect PacketRecovery BoundedBank
open Bank (add)
universe w
variable {K : Type w} [CommRing K] {ok : K → Prop} {I J O T R S L : Type}
variable (A : Safe ok I)

def many (A : Safe ok I) {J : Type} [DecidableEq J] (l : List J) (W : J → Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W j)
      (fun D => ∀ o, D.Has (fun x => Y x j o))) :
    A.Builds (2*(l.map W).sum)
      (fun D => ∀ j ∈ l, ∀ o, D.Has (fun x => Y x j o)) := by
  match l with
  | [] => exact ⟨A,by simp,A.self,fun _ h => False.elim (List.not_mem_nil h)⟩
  | j :: l =>
    obtain ⟨B,hb,ab,b⟩ := one j List.mem_cons_self A A.self
    obtain ⟨D,hd,bd,d⟩ := many B l W Y (fun i hi C bc =>
      one i (List.mem_cons_of_mem _ hi) C (thenKeep ab bc))
    refine ⟨D,?_,thenKeep ab bd,?_⟩
    · rw [List.map_cons,List.sum_cons,Nat.mul_add]; omega
    · intro i hi o
      by_cases h : i = j
      · subst i; exact bd _ (b o)
      · exact d i ((List.mem_cons.mp hi).resolve_left h) o

def repeatCalls [DecidableEq J] (l : List J) (W : Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W)
      (fun D => ∀ o, D.Has (fun x => Y x j o))) :
    A.Builds (2*(l.length*W))
      (fun D => ∀ j ∈ l, ∀ o, D.Has (fun x => Y x j o)) := by
  simpa only [List.map_const',List.sum_replicate_nat] using A.many l (fun _ => W) Y one

def calls [DecidableEq J] (l : List J) (D : Network K L O) (X : (I → K) → J → L → K)
    (ins : ∀ j ∈ l, ∀ i, A.Has (fun x => X x j i)) (safe : Allowed ok D.gates) :
    A.Builds (2*(l.length*D.cost))
      (fun B => ∀ j ∈ l, ∀ o, B.Has (fun x => D.eval (X x j) o)) := by
  apply repeatCalls A l D.cost (fun x j => D.eval (X x j))
  intro j hj B ab
  obtain ⟨E,h,be,e⟩ := B.call D (fun x => X x j) (fun i => ab _ (ins j hj i)) safe
  exact ⟨E,by omega,be,e⟩

def adder (A : Safe ok I) {L : Type} (c : Adder J L) (X : (I → K) → L → K)
    (ins : ∀ i, A.Has (fun x => X x i)) :
    A.Builds (2*c.cost) (fun B => ∀ j, B.Has (fun x => c.eval (X x) j)) := by
  match c with
  | .finish o =>
    refine ⟨A,Nat.le_add_right ..,A.self,?_⟩
    intro j
    cases h : o j <;> simp only [Adder.eval,h,Option.elim]
    · exact A.nil
    · exact ins _
  | .step i j c =>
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
    obtain ⟨D,hd,bd,d⟩ := adder B c Z hit
    change B.N.cost ≤ A.N.cost + 2 at hb
    refine ⟨D,?_,thenKeep ab bd,d⟩
    rw [Adder.cost]
    omega

def read {D : Type} [DecidableEq T] (l : List D) (key : D → T) (Y : (I → K) → D → J → K)
    (ready : ∀ i ∈ l, ∀ j, A.Has (fun x => Y x i j)) (k : T) (j : J) :
    A.Has (fun x => lookup k (fun _ => 0) (l.map (fun i => (key i,Y x i))) j) := by
  match l with
  | [] => exact A.nil
  | i :: l =>
    by_cases e : key i = k
    · simp only [List.map_cons,lookup,ite_eq_left e]
      exact ready i List.mem_cons_self j
    · simp only [List.map_cons,lookup,ite_eq_right e]
      exact read l key Y (fun t ht => ready t (List.mem_cons_of_mem _ ht)) k j

def look [DecidableEq T] (l : List T) (Y : (I → K) → T → J → K)
    (ready : ∀ i ∈ l, ∀ j, A.Has (fun x => Y x i j)) (k : T) (j : J) :
    A.Has (fun x => lookup k (fun _ => 0) (l.map (fun i => (i,Y x i))) j) := by
  match l with
  | [] => exact A.nil
  | i :: l =>
    by_cases e : i = k
    · simp only [List.map_cons,lookup,ite_eq_left e]
      exact ready i List.mem_cons_self j
    · simp only [List.map_cons,lookup,ite_eq_right e]
      exact look l Y (fun t ht => ready t (List.mem_cons_of_mem _ ht)) k j


end ThinMatmul.Addressed.Safe
