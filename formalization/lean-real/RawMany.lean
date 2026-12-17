import RawBank

/-! An extension built at an intermediate bank can read all old
values by the saved path. One comparison is charged for each index
visited by a query, including the ones that fail. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 4400
namespace ThinMatmul.RawPort
open Lean.Grind Transpose GroupedRect Addressed PacketRecovery
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
  {I J L O T : Type} {p q r z u v : ℕ}
  {A B C : Safe ok I}

def Fetch (Y : (I → K) → L → K) (D : Safe ok I) := ∀ o, D.Has (fun x => Y x o)
def Block (A : Safe ok I) (Y : (I → K) → L → K)
    (b : A.Builds z (Fetch Y)) (p q : ℕ) :=
  Built b p q × (∀ i, Read (b.result i).val (p+q))

def Family (l : List J) (Y : (I → K) → J → L → K) (D : Safe ok I) :=
  ∀ j ∈ l, ∀ o, D.Has (fun x => Y x j o)

def Bundle (A : Safe ok I) (l : List J) (Y : (I → K) → J → L → K)
    (b : A.Builds z (Family l Y)) (p q : ℕ) :=
  Built b p q × (∀ i h j, Read (b.result i h j).val (p+q))

def many {p : ℕ} (A : Safe ok I) [DecidableEq J] (l : List J) (W : J → Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W j)
      (fun D => ∀ o, D.Has (fun x => Y x j o)))
    (start : State A p)
    (step : ∀ j hj B keep, ∀ t : ℕ, Carry keep t → State B (p+t) →
      Block B (fun x => Y x j) (one j hj B keep) (p+t) q) :
    Bundle A l Y (A.many l W Y one) p (l.length*(q+1)) := by
  match l with
  | [] =>
    rw [Safe.many,List.length_nil,Nat.zero_mul]
    exact ⟨⟨start,stay A,rfl⟩,fun _ h => False.elim (List.not_mem_nil h)⟩
  | j::l =>
    rw [Safe.many,List.length_cons,Nat.succ_mul l.length]
    let a := one j List.mem_cons_self A A.self
    let tail := fun i (hi : i ∈ l) (C : Safe ok I) (bc : a.dest.Keeps C) =>
      one i (List.mem_cons_of_mem j hi) C (Safe.thenKeep a.saves bc)
    let h := step j List.mem_cons_self A A.self 0 (stay A) start
    have go (i : J) (hi : i ∈ l) (C : Safe ok I) (bc : a.dest.Keeps C) (t : ℕ)
        (r : Carry bc t) (v : State C (p+q+t)) :
        Block C (fun x => Y x i) (tail i hi C bc) (p+q+t) q := by
      rw [Nat.add_assoc p q t] at v ⊢
      exact step _ _ C _ (q+t) (chain h.1.keep r) v
    let f := many a.dest l W Y tail h.1.state go
    refine ⟨⟨f.1.state.widen (by omega),Carry.widen (chain h.1.keep f.1.keep) (by omega),h.1.inputs.trans f.1.inputs⟩,?_⟩
    intro i hi o
    by_cases e : i = j
    · subst i
      simp only [↓reduceDIte]
      exact ((f.1.keep (h.2 o)).spend 1).widen (by omega)
    · simp only [e,↓reduceDIte]
      exact ((f.2 i ((List.mem_cons.mp hi).resolve_left e) o).spend 1).widen (by omega)

def repeated (A : Safe ok I) [DecidableEq J] (l : List J) (W : Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W)
      (fun D => ∀ o, D.Has (fun x => Y x j o)))
    (start : State A p)
    (step : ∀ j hj B keep, ∀ t : ℕ, Carry keep t → State B (p+t) →
      Block B (fun x => Y x j) (one j hj B keep) (p+t) q) :
    Bundle A l Y (A.repeatCalls l W Y one) p (l.length*(q+1)) := by
  have transport {a b : ℕ} (h : a = b) (x : A.Builds a (Family l Y))
      (e : A.Builds a (Family l Y) = A.Builds b (Family l Y))
      (w : Bundle A l Y x p (l.length*(q+1))) :
      Bundle A l Y (e.mp x) p (l.length*(q+1)) := by subst b; exact w
  unfold Safe.repeatCalls
  apply transport
  · exact many A l (fun _ => W) Y one start step
  simp [List.map_const']

def calls (A : Safe ok I) [DecidableEq J] (l : List J) (D : Network K L O) (X : (I → K) → J → L → K)
    (ins : ∀ j ∈ l, ∀ i, A.Has (fun x => X x j i)) (safe : Allowed ok D.gates)
    (a : State A p) (d : RawCode D q) (get : ∀ j h i, Read (ins j h i).val p) :
    Bundle A l (fun x j => D.eval (X x j)) (A.calls l D X ins safe) p (l.length*(q+1+1)) := by
  unfold Safe.calls
  apply repeated _ _ _ _ _ a
  intro j hj B ab t lift s
  dsimp only
  exact call B D (fun x => X x j) (fun i => ab _ (ins j hj i)) safe s d
    (fun i => lift (get _ _ _))

end ThinMatmul.RawPort
