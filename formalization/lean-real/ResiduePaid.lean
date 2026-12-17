import ResiduePrice

/-! Instantiate the file generator on the same modulus and route as
the archived program, for every retained aspect and depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
namespace ThinMatmul.BudgetTransfer.Flat.Paid
open SmoothOrders ShortListScale IntegerChoice
variable {n N L t : ℕ} (h : Paid n t L) (hl : 184921 ≤ L)
  (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def vectorBill :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let b := route hl hd hu g
  let R := reserve hd hu (script h.large (depth a) j.val) h.large i
  exportPrice R.1 b N

theorem vectorBill_le : h.vectorBill hl j a i ≤ exportLimit N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let b := route hl hd hu g
  let R := reserve hd hu (script h.large (depth a) j.val) h.large i
  have sm := (order_code (script h.large (depth a) j.val) h.large (by simp) b.path.built.hd hu).2.1 i
  exact exportPrice_le R.1 b (route_timed hl hd hu g) sm (page_budget h.large a)

end ThinMatmul.BudgetTransfer.Flat.Paid
