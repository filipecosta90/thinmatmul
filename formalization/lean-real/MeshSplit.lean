import MeshFourier
import KernelCost

/-! A charged integer implementation of the two maps used by
Recover.Direct.narrow. It returns exactly the integer in the common
tower and accounts for both the quotient and backwards solve. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
namespace ThinMatmul.Aspect.Mesh.Trace
open PolynomialSplit BinarySplit
open IntegralAlgebra Modular.Charge
open Interpolate (Local unitPoly)
open BatchRestriction (impulse)
variable {m p a b c r : ℕ} {hm : 0 < m}

def ticks (p : ℕ) := 16*p+32

def singleBit (x : Local (p+2)) (j : Fin (p+2)) (k : ℕ) :
    Ticket 3 (single (K:=K hm) x j k) := by
  unfold single
  split
  · unfold unitPoly
    split
    · exact Ticket.one.tick 2
    · exact Ticket.zero.tick 2
  · exact Ticket.zero.tick 2

def give (hm : 0<m) (a b c r : ℕ)
    (l : Fin 4) (x : Local (p+2)) (i : BatchRestriction.Cell p (b+r)) :
    Ticket (ticks p) (inputMap (K:=K hm) a b c r l x i) := by
  unfold inputMap BinarySplit.source
  split
  · exact (((singleBit x i.1.castSucc i.2.val).sub
      (Ticket.shifted (singleBit x i.1.succ) r i.2.val)).tick 1).weaken
      (by unfold ticks;omega)
  refine Ticket.weaken (Ticket.merged _ ?_ r p i.1 i.2.val) (by unfold ticks;omega)
  intro k
  unfold PolynomialSplit.pack
  split
  · exact Ticket.zero.tick 3
  split
  · unfold unitPoly
    split
    · exact Ticket.one.tick 3
    · exact Ticket.zero.tick 3
  exact Ticket.zero.tick 3

def impulseBit {u : ℕ} (x : BatchRestriction.Cell p u) (j : Fin (p+1)) (k : ℕ) :
    Ticket 2 (impulse (K:=K hm) x j k) := by
  unfold impulse
  split
  · exact Ticket.one.tick 1
  exact Ticket.zero.tick 1

def readSplit (hm : 0<m) (a b c r : ℕ)
    (l : Fin 4) (x : Local (p+2)) (i : BatchRestriction.Cell p (b+r+a)) :
    Ticket (ticks p) (outputMap (K:=K hm) a b c r l x i) := by
  unfold outputMap readout
  split
  · refine Ticket.weaken ((Ticket.back (impulseBit i)
      (fun k => (Ticket.combined (impulseBit i) r ((p+1)*r+k)).neg)
      r x.1 x.2).tick 1) (by unfold ticks;omega)
  unfold Q middle
  split
  · exact ((Ticket.combined (impulseBit i) r _).tick 3).weaken (by unfold ticks;omega)
  exact (Ticket.zero.tick 3).weaken (by unfold ticks;omega)

variable {x : K hm}
def traffic (t : Ticket (ticks p) x) := t.ops * (3*(ticks p+2))

theorem exact (t : Ticket (ticks p) x) :
    Recover.integral hm x = (tower m).D.embed t.raw.val ∧
    (∃ cost, Ledger t.ops t.raw.val cost ∧ cost ≤ traffic t) ∧
    traffic t ≤ ticks p * (3*(ticks p+2)) := by
  obtain ⟨c,h⟩ := t.trace
  exact ⟨t.raw.integral,⟨c,h,h.bits t.paid⟩,Nat.mul_le_mul_right _ t.paid⟩

end ThinMatmul.Aspect.Mesh.Trace
