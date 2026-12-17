import ResidueFinishXRates

/-! A conservative price for the cleared signed edge tables at
every occurrence, including normalization on the reserved grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open IntegralAlgebra.Modular.Expr.Select
open Cascade.Compile (Poly)
open private page_small viewOf from WindowReceipt
variable {n t L D N : ℕ}


def shortLimit (L D N : ℕ) :=
  Numeric.columnsMax (8*N) (viewBase (scaleCost L) D (8*N))

theorem shortLimit_poly (L D : ℕ) : Poly (shortLimit L D) :=
  Numeric.columns_poly ((Poly.constant 8).mul Poly.linear) (basePrice_poly _ _)

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def shortBill :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let z := script h.large (depth a) j.val
  let w := Select.padding (lengthAt n z.lists) n (2^maxBits n) i
  Numeric.allColumns (IntegralPlain.chosen z i) n (depth a) (Ports.inputs b).slots.size (paddedAt w) z.lists

include deg in
theorem shortBill_le : h.shortBill hl j a i ≤ shortLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let z := script h.large (depth a) j.val
  let w := Select.padding (lengthAt n z.lists) n (2^maxBits n) i
  have order := (order_code z h.large (by simp) b.path.built.hd hu).2.2.1 i
  have mm := (order_code z h.large (by simp) b.path.built.hd hu).2.1 i
  exact Numeric.columns_bound z (paddedAt w) h.large hu ((Nat.le_add_right _ _).trans order)
    (Sweep.room h.large hd (page_budget h.large a)).1
    (page_small h hl deg j a i (h.kits hl j a i)).s
    (mm.trans (Sweep.room h.large hd (page_budget h.large a)).2)

end Paid
end ThinMatmul.BudgetTransfer.Flat
