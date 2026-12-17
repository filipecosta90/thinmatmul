import RamPortMatch
import RamPortProject

/-! Projection reads the most recent write to an algebra register.
Keep an immutable lookup recipe over the updates. It compares the
original operands by the concrete shape test and directly returns
the destination register in the integer network. In particular there
is no search of the (potentially enormous) set of unused registers. -/
namespace ThinMatmul.WordRAM.Flat.Registers
open Transpose GroupedRect BatchBuilder
variable {I R J O A : Type} {q t a : ℕ}

structure Live (B : Cells I R a) (t : ℕ) where
  origin : I → B.N.Reg
  zero : B.N.Reg
  read : R → Fin a → B.N.Reg × ℕ
  io : ∀ i, origin i = B.N.input i
  src : ∀ i, origin i = B.N.output (B.source i)
  blank : zero = B.N.output B.zero
  ok : ∀ r i, (read r i).1 = B.N.output (B.row r i)
  fee : ∀ r i, (read r i).2 ≤ t

namespace Live
variable {B : Cells I R a}

def root [DecidableEq I] (s : Schedule I) (nd : s.entries.Nodup) :
    Live (Cells.init (R:=R) (a:=a) s nd) 4 where
  origin := Sum.inl
  zero := .inr ()
  read _ _ := (.inr (),4)
  io _ := rfl
  src _ := rfl
  blank := rfl
  ok _ _ := rfl
  fee _ _ := le_rfl

variable [DecidableEq R] (m : Match R q)

def clear (p : Live B t) (r : R) :
    Live ({ B with row := put B.row r (fun _ => B.zero) }) (t+(q+32)) where
  origin := p.origin
  zero := p.zero
  read s i :=
    let v := m.test s r
    if v.1 then (p.zero,v.2+8)
    else let z := p.read s i; (z.1,v.2+z.2+8)
  io := p.io
  src := p.src
  blank := p.blank
  ok s i := by
    by_cases e : s=r
    · simp only [ite_eq_left ((m.eq s r).mpr e),put,ite_eq_left e,p.blank]
    · simp only [ite_eq_right (mt (m.eq s r).mp e),put,ite_eq_right e,p.ok]
  fee s i := by
    have := m.bound s r
    have := p.fee s i
    dsimp only
    split <;> dsimp only <;> omega

/-- Extend by a dense replacement row. Accessing its destination is
two tags. Each previous address gains one tag. -/
def record (p : Live B t) (r : R) [DecidableEq J] (s : Schedule J)
    (nd : s.entries.Nodup) (M : Fin a → J → ℤ) (f : J → B.O) :
    Live (B.record r (Dense.network s (Schedule.fin a) nd (List.nodup_finRange _) M) f)
      (t+(q+32)) where
  origin i := .inl (p.origin i)
  zero := .inl p.zero
  read y i :=
    let v := m.test y r
    if v.1 then (.inr (.inr (.inl i)),v.2+16)
    else let z := p.read y i; (.inl z.1,v.2+z.2+16)
  io i := congrArg Sum.inl (p.io i)
  src i := congrArg Sum.inl (p.src i)
  blank := congrArg Sum.inl p.blank
  ok y i := by
    by_cases e : y=r
    · rw [ite_eq_left ((m.eq y r).mpr e)]
      simp only [Cells.record,put,ite_eq_left e]
      rfl
    · rw [ite_eq_right (mt (m.eq y r).mp e)]
      simp only [Cells.record,put,ite_eq_right e,Function.comp_apply,p.ok]
      rfl
  fee y i := by
    have := m.bound y r
    have := p.fee y i
    dsimp only
    split <;> dsimp only <;> omega

def mix (p : Live B t) (r : R) (y : Fin a → B.O) (c : Fin a → ℤ) :
    Live (B.combine r y c) (t+(q+32)) :=
  record m p r (BatchBuilder.inputs a) (inputs_nd a) (slopes c) (Sum.elim (B.row r) y)

variable [Lean.Grind.CommRing A] (D : Copies.Coordinates ℤ A a)

def step (p : Live B t) :
    (g : Gate A R) → Live (Cells.write D B g) (t+(q+32))
  | .clear r => clear m p r
  | .add r y => mix m p r (B.row y) (fun _ => 1)
  | .sub r y => mix m p r (B.row y) (fun _ => -1)
  | .scale c r => record m p r (Schedule.fin a) (List.nodup_finRange _)
      (fun i j => D.coord i (c*D.base j)) (B.row r)

def widen (p : Live B t) {z : ℕ} (le : t ≤ z) : Live B z :=
  {p with fee := fun r i => (p.fee r i).trans le}

def gates : (gs : List (Gate A R)) → (B : Cells I R a) → {t : ℕ} → Live B t →
    Live (gs.foldl (Cells.write D) B) (t+gs.length*(q+32))
  | [],_,_,p => p.widen (by simp)
  | g::l,B,_,p =>
    (gates l (Cells.write D B g) (step m D p g)).widen (by rw [List.length_cons,Nat.succ_mul];omega)

def load (f : I → R) : (xs : List I) → (B : Cells I R a) → {t : ℕ} → Live B t →
    Live (xs.foldl (Cells.inject D f) B) (t+xs.length*(q+32))
  | [],_,_,p => p.widen (by simp)
  | i::l,B,_,p =>
    (load f l (Cells.inject D f B i)
      (mix m p (f i) (fun _ => B.source i) (fun j => D.coord j 1))).widen
        (by rw [List.length_cons,Nat.succ_mul];omega)

end Live
end ThinMatmul.WordRAM.Flat.Registers
