import RamPortLive

/-! Produce the actual integer gate operands. Immutable old words gain
a single constructor tag per graft. Dense coefficient computations and
preprojection enumeration are separate. The count is for emitting
the gate skeleton and looking up its register operands. -/
namespace ThinMatmul.WordRAM.Flat.Registers
open Transpose GroupedRect BatchBuilder
variable {I J O T R A : Type} {a q t k : ℕ}

structure Body (P : Network ℤ I O) (t : ℕ) where
  list : List (Gate ℤ P.Reg)
  exact : list = P.gates
  cost : ℕ
  bound : cost ≤ t*(P.gates.length+1)

namespace Body
variable {P : Network ℤ I O}

def widen (p : Body P t) (h : t ≤ k) : Body P k :=
  {p with bound := p.bound.trans (Nat.mul_le_mul_right _ h)}

/-- Each bridge request reads explicit data by the supplied metered
feed. The bound allows each request its full worst-case count, then
charges for every tag and every traversal of the gate streams. -/
def attach (p : Body P t) (Q : Network ℤ J T) (f : J → O) (feed : J → P.Reg × ℕ)
    (ok : ∀ j, (feed j).1 = P.output (f j)) (le : ∀ j, (feed j).2 ≤ t) :
    Body (Bank.graft P Q f) (t+32) where
  list := (p.list.map (Link.move Sum.inl)) ++
    (Q.inputs.entries.map (Link.bridge (fun j => (feed j).1) Q.input)) ++
    Q.gates.map (Link.move Sum.inr)
  exact := by
    rw [p.exact, show (fun j => (feed j).1) = P.output ∘ f from funext ok]
    rfl
  cost := p.cost + (Q.inputs.entries.map (fun j => (feed j).2)).sum +
    32*(p.list.length+Q.inputs.entries.length+Q.gates.length+1)
  bound := by
    have h (l : List J) : (l.map (fun j => (feed j).2)).sum ≤ t*l.length := by
      induction l with
      | nil => simp
      | cons j l ih =>
        rw [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,add_comm _ t]
        exact Nat.add_le_add (le _) ih
    simp only [Bank.graft,Link.link,Bank.ports,List.length_append,List.length_map,p.exact]
    rw [add_mul]
    apply Nat.add_le_add _ le_rfl
    apply (Nat.add_le_add p.bound (h Q.inputs.entries)).trans
    rw [←mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

end Body

structure Table (B : Cells I R a) (t : ℕ) where
  live : Live B t
  data : Body B.N t

namespace Table
variable {B : Cells I R a}

def root [DecidableEq I] (s : Schedule I) (nd : s.entries.Nodup) :
    Table (Cells.init (R:=R) (a:=a) s nd) 4 :=
  ⟨Live.root s nd,⟨[],rfl,0,Nat.zero_le _⟩⟩

def widen (p : Table B t) (h : t ≤ k) : Table B k :=
  ⟨p.live.widen h,p.data.widen h⟩

variable [DecidableEq R] (m : Match R q)

def mix (p : Table B t) (r : R) (y : Fin a → B.O) (c : Fin a → ℤ)
    (feed : Fin a → B.N.Reg × ℕ) (ok : ∀ i, (feed i).1 = B.N.output (y i))
    (le : ∀ i, (feed i).2 ≤ t) : Table (B.combine r y c) (t+(q+32)) where
  live := Live.mix m p.live r y c
  data := (p.data.attach (mixer c) (Sum.elim (B.row r) y) (Sum.elim (p.live.read r) feed)
    (by intro j; cases j with
        | inl i => exact p.live.ok r i
        | inr i => exact ok i)
    (by intro j; cases j with
        | inl i => exact p.live.fee r i
        | inr i => exact le i)).widen (by omega)

variable [Lean.Grind.CommRing A] (D : Copies.Coordinates ℤ A a)

def step (p : Table B t) : (g : Gate A R) → Table (Cells.write D B g) (t+(q+32))
  | .clear r => ⟨Live.clear m p.live r,p.data.widen (Nat.le_add_right ..)⟩
  | .add r y => mix m p r (B.row y) (fun _ => 1)
      (p.live.read y) (p.live.ok y) (p.live.fee y)
  | .sub r y => mix m p r (B.row y) (fun _ => -1)
      (p.live.read y) (p.live.ok y) (p.live.fee y)
  | .scale c r => ⟨Live.step m D p.live (.scale c r),
      (p.data.attach (Cells.mult D c) (B.row r)
        (p.live.read r) (p.live.ok r) (p.live.fee r)).widen (by omega)⟩

def gates : (gs : List (Gate A R)) → (B : Cells I R a) → {t : ℕ} → Table B t →
    Table (gs.foldl (Cells.write D) B) (t+gs.length*(q+32))
  | [],_,_,p => p.widen (by simp)
  | g::l,B,_,p =>
    (gates l (Cells.write D B g) (step m D p g)).widen (by rw [List.length_cons,Nat.succ_mul];omega)

def load (f : I → R) : (xs : List I) → (B : Cells I R a) → {t : ℕ} → Table B t →
    Table (xs.foldl (Cells.inject D f) B) (t+xs.length*(q+32))
  | [],_,_,p => p.widen (by simp)
  | i::l,B,t,p =>
    (load f l (Cells.inject D f B i)
      (mix m p (f i) (fun _ => B.source i) (fun j => D.coord j 1)
        (fun _ => (p.live.origin i,t)) (fun _ => p.live.src i) (fun _ => le_rfl))).widen
        (by rw [List.length_cons,Nat.succ_mul];omega)

def ticks (P : Network A I O) (q : ℕ) :=
  4+P.inputs.size*(q+32)+P.gates.length*(q+32)

def build [DecidableEq I] (P : Network A I O) (c : Match P.Reg q) :
    Table (Cells.lift D P) (ticks P q) :=
  letI := P.eqReg
  gates c D P.gates _
    (load c D P.input P.inputs.entries (Cells.init P.inputs P.inDistinct)
      (root _ _))

def prepared [DecidableEq I] (P : Network A I O) (u : WireNames.Labels k t P.Reg) :
    Table (Cells.lift D P) (ticks P (80*(k+1)*t+4)) :=
  build D P (typed u)

end Table
end ThinMatmul.WordRAM.Flat.Registers
