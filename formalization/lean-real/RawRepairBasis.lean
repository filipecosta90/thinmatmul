import RegRepair
import RawAPI

/-! Generate concrete old and new packet addresses while building
the integer-free recovery network. A saved address receives an old
branch tag on each graft. New outputs always use the fresh branch.
Arithmetic on symbols is kept separate from register address coding. -/
namespace ThinMatmul.RawPort.Repair
open Transpose GroupedRect PlainPacket PlainPacket.Computed
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {X I J U : Type}
  {s t k n m z H : ℕ}

structure Address {X : Type} (x : X) (n : ℕ) where
  raw : X × ℕ
  hit : raw.1 = x
  fee : raw.2 ≤ n

namespace Address
variable {x : X}

def relax (p : Address x n) (h : n ≤ m) : Address x m :=
  ⟨p.raw,p.hit,p.fee.trans h⟩

def replace (p : Address x n) {y : X} (e : x = y) : Address y n :=
  ⟨p.raw,p.hit.trans e,p.fee⟩

def left (p : Address x n) (Y : Type) : Address (Sum.inl (β:=Y) x) (n+8) :=
  ⟨(.inl p.raw.1,p.raw.2+8),congrArg Sum.inl p.hit,Nat.add_le_add_right p.fee _⟩

def charge (p : Address x n) (k : ℕ) : Address x (n+k) :=
  ⟨(p.raw.1,p.raw.2+k),p.hit,Nat.add_le_add_right p.fee k⟩
end Address

variable {A B C : Bank K U}

def Retained (f : Keeps A B) (n : ℕ) :=
  ∀ (a : (U → K) → K) (i : Has A a) (t : ℕ), Address i.val t → Address (f a i).val (t+n)

def same (A : Bank K U) : Retained (fun _ h => h : Keeps A A) 0 :=
  fun _ _ _ p => p

def Retained.relax {f : Keeps A B} (p : Retained f n) (h : n ≤ m) : Retained f m :=
  fun _ _ _ a => (p _ _ _ a).relax (Nat.add_le_add_left h _)

def together {f : Keeps A B} {g : Keeps B C} (p : Retained f n)
    (q : Retained g m) : Retained (keep f g) (n+m) :=
  fun a i k r => (q a (f a i) (k+n) (p a i k r)).relax (Nat.add_assoc ..).le

structure Ready {c : ℕ} {P : Bank K U → Type} (p : Builds A c P)
    (t n : ℕ) where
  code : RawCode p.after.N t
  saved : Retained p.old n

def minus (K : Type u) : RawCode (subtract K) 24 where
  gates := [.sub false true]
  src i := (i,4)
  dst _ := (false,4)
  cost := 12
  exact := rfl
  src_ok _ := rfl
  dst_ok _ := rfl
  bound := by change 12 ≤ (1+1)*24;decide
  src_fee _ := by dsimp only;decide
  dst_fee _ := by dsimp only;decide

def unitCost (H : ℕ) := H+128

def difference (A : Bank K U) (a b : (U → K) → K) (ha : Has A a) (hb : Has A b)
    (v : RawCode A.N t) (i : Address ha.val n) (j : Address hb.val n) (room : n ≤ H) :
    let p := Computed.sub A a b ha hb
    Ready p (t+unitCost H) 8 × Address p.out.val 8 := by
  let pin (x : Bool) := if x then hb.val else ha.val
  let fetch (x : Bool) := if x then (j.raw.1,j.raw.2+4) else (i.raw.1,i.raw.2+4)
  have hit : ∀ x, (fetch x).1 = pin x := by
    intro x;cases x
    · exact i.hit
    · exact j.hit
  have small : ∀ x, (fetch x).2 ≤ H+4 := by
    intro x;cases x
    · exact Nat.add_le_add_right (i.fee.trans room) _
    · exact Nat.add_le_add_right (j.fee.trans room) _
  let M := v.graft (minus K) pin fetch hit small
  refine ⟨⟨M.widen (by unfold unitCost;omega),?_⟩,⟨(.inr (),8),rfl,le_rfl⟩⟩
  intro f h k p
  exact p.left Unit

def spent (t H x : ℕ) := t + x*unitCost H

theorem spent_join (t H x y : ℕ) :
    spent (spent t H x) H y = spent t H (x+y) := by
  simp only [spent,Nat.add_mul,Nat.add_assoc]

def subs (A : Bank K U) (a : (U → K) → K) (X : (U → K) → I → K)
    (ha : Has A a) (hx : ∀ i, Has A (fun x => X x i))
    (l : List I) (v : RawCode A.N t) (i : Address ha.val n)
    (j : ∀ k, Address (hx k).val n) (space : n+8*l.length ≤ H) :
    let p := Computed.subtract_list A a X ha hx l
    Ready p (spent t H l.length) (8*l.length) × Address p.out.val (n+8*l.length) := by
  match l with
  | [] =>
    rw [Computed.subtract_list]
    exact ⟨⟨v.widen (by simp [spent]),(same A).relax (by simp)⟩,i.relax (by simp)⟩
  | x::l =>
    rw [List.length_cons] at space
    rw [Computed.subtract_list]
    let p := Computed.subtract_list A a X ha hx l
    let r := subs A a X ha hx l v i j (by omega)
    let y := r.1.saved _ (hx x) n (j x)
    let b := difference p.after _ _ p.out (p.old _ (hx x)) r.1.code r.2 y (H:=H) (by omega)
    exact ⟨⟨b.1.code.widen (by rw [List.length_cons,spent,spent,Nat.succ_mul];omega),
      (together r.1.saved b.1.saved).relax (by rw [List.length_cons];omega)⟩,
      b.2.relax (by rw [List.length_cons];omega)⟩

end ThinMatmul.RawPort.Repair

