import RawAPI
import RegScan

/-! Address production in the preprojection bank. A selector carries
the actual port and its query charge. Extending the bank adds one
tag to every surviving value. Each new instruction can therefore
afford to re-read its source address from the original input. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ThinMatmul.RawPort
open Lean.Grind Transpose GroupedRect Addressed
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
  {I J L O T : Type} {p q r z u v : ℕ}
  {A B C : Safe ok I}

structure Read {α : Type} (x : α) (p : ℕ) where
  out : α × ℕ
  hit : out.1 = x
  fee : out.2 ≤ p

def Read.widen {α : Type} {x : α} (a : Read x p) (h : p ≤ q) : Read x q :=
  ⟨a.out,a.hit,a.fee.trans h⟩

def Read.spend {α : Type} {x : α} (a : Read x p) (t : ℕ) :
    Read x (p+t) := ⟨(a.out.1,a.out.2+t),a.hit,Nat.add_le_add_right a.fee _⟩

def Read.left {x : I} (a : Read x p) : Read (Sum.inl (β:=J) x) (p+1) :=
  ⟨(.inl a.out.1,a.out.2+1),congrArg Sum.inl a.hit,Nat.succ_le_succ a.fee⟩

def Read.ret {α : Type} (x : α) : Read x 1 := ⟨(x,1),rfl,le_rfl⟩

def Read.cast {α : Type} {x y : α} (a : Read x p) (h : x = y) : Read y p :=
  ⟨a.out,a.hit.trans h,a.fee⟩

def cap (s : ℕ) := (s+64)^2
theorem more (h : p ≤ q) : cap p ≤ cap q := Nat.pow_le_pow_left (Nat.add_le_add_right h _) _

structure State (A : Safe ok I) (p : ℕ) where
  bank : RawCode A.N (cap p)
  zero : Read A.zero.val p

def State.widen (a : State A p) (h : p ≤ q) : State A q :=
  ⟨a.bank.widen (more h),a.zero.widen h⟩

def Carry (f : A.Keeps B) (q : ℕ) :=
  ∀ {p : ℕ} {g} {x : A.Has g}, Read x.val p → Read (f g x).val (p+q)

def Carry.widen {f : A.Keeps B} (a : Carry f q) (e : q ≤ r) : Carry f r :=
  fun b => (a b).widen (Nat.add_le_add_left e _)

def stay (A : Safe ok I) : Carry A.self 0 := fun a => a

def chain {f : A.Keeps B} {g : B.Keeps C} (a : Carry f q) (b : Carry g r) :
    Carry (Safe.thenKeep f g) (q+r) := fun x => (b (a x)).widen (by omega)

structure Done (A B : Safe ok I) (f : A.Keeps B) (p q : ℕ) where
  state : State B (p+q)
  keep : Carry f q
  inputs : A.N.inputs = B.N.inputs

abbrev Built {Z : Safe ok I → Type} (d : A.Builds z Z) (p q : ℕ) :=
  Done A d.dest d.saves p q

def Done.widen {f : A.Keeps B} (a : Done A B f p q)
    (h : q ≤ r) : Done A B f p r :=
  ⟨a.state.widen (Nat.add_le_add_left h _),Carry.widen a.keep h,a.inputs⟩

def call (A : Safe ok I) (D : Network K J O) (X : (I → K) → J → K)
    (ins : ∀ j, A.Has (fun x => X x j)) (safe : Allowed ok D.gates)
    (a : State A p) (d : RawCode D q) (get : ∀ j, Read (ins j).val p) :
    let b := A.call D X ins safe
    Built b p (q+1) × (∀ i, Read (b.result i).val (p+(q+1))) := by
  have h : cap p + q + p + 64 ≤ cap (p+(q+1)) := by
    unfold cap
    nlinarith
  let k := a.bank.graft d (fun j => (ins j).val) (fun j => (get j).out)
    (fun j => (get j).hit) (fun j => (get j).fee)
  refine ⟨⟨⟨k.widen h,a.zero.left.widen (by omega)⟩,?_,rfl⟩,?_⟩
  · intro i g x v
    exact v.left.widen (by omega)
  · intro j
    exact (Read.ret (Sum.inr (α:=A.O) j)).widen (by omega)

def beginBank [DecidableEq I] (ok : K → Prop) (s : Schedule I) (nd : s.entries.Nodup) :
    State (Safe.start ok s nd) 1 :=
  ⟨⟨[],fun i => (.inl i,1),fun i => (i,1),0,rfl,fun _ => rfl,fun _ => rfl,
    Nat.zero_le _,fun _ => by change 1 ≤ cap 1;decide,fun _ => by change 1 ≤ cap 1;decide⟩,Read.ret _⟩

open PacketRecovery

def Terminal (t : ℕ) : {J O : Type} → Adder O J → Type
  | _, _, .finish f => ∀ j, Read (f j) t
  | _, _, .step _ _ c => Terminal t c

end ThinMatmul.RawPort
