import PlainInput
import TiltAreaBits

/-! A direct tensor-power list for positive tilt. Every tuple of
physical slots supplies one additional first-leg row. The product
wires select these rows by their actual output ports. -/

set_option autoImplicit false

namespace ThinMatmul.BudgetTransfer
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
noncomputable section

def wideFactor (n q M : ℕ) (A : ℝ) : ℝ :=
  (2:ℝ) ^ (2*(M:ℝ)^2*q/n + A*((Φ n:ℝ)+M*(q:ℝ)/n))

def wideAllowance (C : ℕ) : ℝ := 30000+10*C

def widePad (n d M : ℕ) : ℝ := ((2^(RunLoans.tiltBits n d M+2*Φ n):ℕ):ℝ)

namespace Seed

variable {I x y k m n q t d C W : ℕ} {padLimit : ℝ} (a : Seed n d I x y k C m W padLimit)

def slotOf (j : Fin a.layout.slots.size) : a.S := a.layout.slots.entries.get j

def numberOf (w : Fin a.r) : Fin a.layout.slots.size :=
  ⟨a.layout.slots.entries.idxOf (a.slot w),
    List.idxOf_lt_length_of_mem (a.layout.slots.covers _)⟩

theorem slotOf_numberOf (w : Fin a.r) : a.slotOf (a.numberOf w) = a.slot w :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (a.layout.slots.covers _))

def address : (t : ℕ) → Fin (a.r^t) → Fin (a.layout.slots.size^t)
  | 0, _ => (wire a.layout.slots.size).unit
  | t+1, w =>
    (wire a.layout.slots.size).join t (a.numberOf ((wire a.r).split t w).1)
      (address t ((wire a.r).split t w).2)

def leftMatrix (u : Fin a.layout.slots.size) (i : Input I x y) :=
  Layer.run (cleared a.X) (PowerDigits.start a.layout a.key i) (a.slotOf u)

def wideList (t : ℕ) :
    ListForm (E m) (Target (I^t) (x^t) (y^t) (k^t)) (a.r^t) (a.layout.slots.size^t) where
  extra := tensor (wire a.layout.slots.size) (block I x y) a.leftMatrix t
  choose w := .inr (a.address t w)
  right := tensor (wire a.r) (block I y k) a.right t
  output w o := tensor (block I x k) (wire a.r) a.output t o w

theorem address_eq (t : ℕ) (i : Input (I^t) (x^t) (y^t)) (w : Fin (a.r^t)) :
    tensor (wire a.layout.slots.size) (block I x y) a.leftMatrix t (a.address t w) i =
      power (Layer.run (cleared a.X)) t (PowerDigits.liftStart a.layout a.key t i)
        (PowerDigits.slots a.slot t w) := by
  induction t with
  | zero => exact (PowerDigits.left_zero ..).symm
  | succ t ih =>
    rw [← (block I x y).back t i,← (wire a.r).back t w,PowerDigits.left_join,
      address,(wire a.r).proj,tensor,(block I x y).proj,(wire a.layout.slots.size).proj,ih]
    unfold leftMatrix
    rw [slotOf_numberOf]

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

theorem wide_valid (t : ℕ) :
    (a.wideList t).multiple (tower m).D.embed ((m^(total a.X a.Y a.Z*t):ℕ):ℤ) := by
  intro i _ j _ o _
  refine Eq.trans ?_ (a.powered t i j o)
  unfold ListForm.coeff PowerDigits.many
  apply MultiTensor.congr_sum
  intro w _
  simp only [wideList,ListForm.row]
  erw [a.address_eq t i w]
  exact Lean.Grind.CommSemiring.mul_comm _ _

end Seed
end
end ThinMatmul.BudgetTransfer
