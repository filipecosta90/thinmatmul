import RegSketch

/-! Structural coverage over the dependent register bank. Old ports
stay available after every insert. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ThinMatmul.WireNames
open Lean.Grind Transpose ScanCircuit GroupedRect PacketRecovery Addressed
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop} {I J O T R S L : Type}
variable (A : Safe ok I)

variable {M : Nat}
def ready (M : Nat) (Z : Safe ok I) := bounded M Z.N
variable (up : 2 ≤ M)
include up

def call (D : Network K J O) (X : (I → K) → J → K)
    (ins : ∀ j, A.Has (fun x => X x j)) (safe : Allowed ok D.gates)
    (start : ready M A) (small : appendable M D) :
    ready M (A.call D X ins safe).dest :=
  graft up start small (fun j => (ins j).val)

def many (A : Safe ok I) [DecidableEq J] (l : List J) (W : J → Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W j)
      (fun D => ∀ o, D.Has (fun x => Y x j o)))
    (start : ready M A)
    (step : ∀ j hj B keep, ready M B → ready M (one j hj B keep).dest) :
    ready M (A.many l W Y one).dest := by
  match l with
  | [] => rw [Safe.many]; exact start
  | j::l =>
    rw [Safe.many]
    let p := one j List.mem_cons_self A A.self
    exact many p.dest l W Y (fun i hi C bc =>
      one i (List.mem_cons_of_mem _ hi) C (Safe.thenKeep p.saves bc))
      (step _ _ _ _ start) (fun _ _ _ _ => step _ _ _ _)

omit up in
def kept {P : Safe ok I → Type} {j k : Nat} (h : j = k)
    (b : A.Builds j P) (e : A.Builds j P = A.Builds k P) (v : ready M b.dest) :
    ready M (e.mp b).dest := by
  subst k
  exact v

def repeated [DecidableEq J] (l : List J) (W : Nat) (Y : (I → K) → J → L → K)
    (one : ∀ j ∈ l, ∀ B : Safe ok I, A.Keeps B → B.Builds (2*W)
      (fun D => ∀ o, D.Has (fun x => Y x j o)))
    (start : ready M A)
    (step : ∀ j hj B keep, ready M B → ready M (one j hj B keep).dest) :
    ready M (A.repeatCalls l W Y one).dest := by
  unfold Safe.repeatCalls
  apply kept
  · simp [List.map_const']
  exact many A l (fun _ => W) Y one start step

def calls [DecidableEq J] (l : List J) (D : Network K L O) (X : (I → K) → J → L → K)
    (ins : ∀ j ∈ l, ∀ i, A.Has (fun x => X x j i)) (safe : Allowed ok D.gates)
    (start : ready M A) (small : appendable M D) :
    ready M (A.calls l D X ins safe).dest := by
  unfold Safe.calls
  apply repeated _ _ _ _ _ start
  intro j hj B ab hb
  exact call B up D (fun x => X x j) (fun i => ab _ (ins j hj i)) safe hb small

def adder (A : Safe ok I) {L : Type} (c : Adder J L) (X : (I → K) → L → K)
    (ins : ∀ i, A.Has (fun x => X x i)) (start : ready M A) :
    ready M (A.adder c X ins).dest := by
  match c with
  | .finish f => rw [Safe.adder]; exact start
  | .step i j c =>
    rw [Safe.adder]
    apply adder _ c
    apply call _ up _ _ _ _ start
    · exact ⟨⟨false⟩,⟨.unit, Nat.zero_le _,Nat.zero_le _⟩⟩
    exact fun _ _ h => False.elim (List.not_mem_nil h)

end ThinMatmul.WireNames
