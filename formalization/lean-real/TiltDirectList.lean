import TiltDirectBase
import FiniteCompile

/-! For direct powers the first leg includes one row per slot tuple.
Read the slot ordinal directly from the flat product record. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

def address : (t : ℕ) → Fin (a.r^t) → Fin (a.s^t)
  | 0, _ => (wire a.s).unit
  | t+1, w =>
    (wire a.s).join t (a.slotCode ((wire a.r).split t w).1)
      (address t ((wire a.r).split t w).2)

def leftMatrix (u : Fin a.s) (i : Input I x y) :=
  Layer.run a.X (PowerDigits.start a.layout a.key i) u

def wideList (t : ℕ) :
    ListForm (E m) (Target (I^t) (x^t) (y^t) (k^t)) (a.r^t) (a.s^t) where
  extra := tensor (wire a.s) (block I x y) a.leftMatrix t
  choose w := .inr (a.address t w)
  right := tensor (wire a.r) (block I y k) a.rightCode t
  output w o := tensor (block I x k) (wire a.r) a.outputCode t o w

theorem address_eq (t : ℕ) (i : Input (I^t) (x^t) (y^t)) (w : Fin (a.r^t)) :
    tensor (wire a.s) (block I x y) a.leftMatrix t (a.address t w) i =
      power (Layer.run a.X) t (PowerDigits.liftStart a.layout a.key t i)
        (PowerDigits.slots a.slotCode t w) := by
  induction t with
  | zero => exact (PowerDigits.left_zero ..).symm
  | succ t ih =>
    rw [← (block I x y).back t i,← (wire a.r).back t w,PowerDigits.left_join,
      address,(wire a.r).proj,tensor,(block I x y).proj,(wire a.s).proj,ih]
    rfl

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

theorem wide_valid (h : a.WideValid n d C M) (t : ℕ) :
    (a.wideList t).multiple (tower m).D.embed ((m^(a.exponent*t):ℕ):ℤ) := by
  intro i _ j _ o _
  have p := PowerDigits.identity _ _ _ _ _ _ _ (tower m).D.embed_one (tower m).D.mul _
    h.single t i j o
  rw [pow_mul,Nat.cast_pow (m^_)]
  refine Eq.trans ?_ p
  unfold ListForm.coeff PowerDigits.many
  apply MultiTensor.congr_sum
  intro w _
  simp only [wideList,ListForm.row]
  erw [a.address_eq t i w]
  exact Lean.Grind.CommSemiring.mul_comm _ _
end ThinMatmul.BudgetTransfer.Flat.Data
