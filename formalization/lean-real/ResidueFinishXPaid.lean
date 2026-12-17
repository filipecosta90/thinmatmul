import ResidueFinishXTable

/-! The x charge is for generating initial Fourier edges on each
piece. Charge even an independent regeneration at each matrix slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open IntegralAlgebra.Modular.Expr.Select
open Cascade.Compile (Poly)
open private page_small viewOf from WindowReceipt
variable {n t L D N : ℕ}

def xLimit (L D N : ℕ) :=
  let V := viewBase (scaleCost L) D (8*N)
  V * (10*(8*N)*Numeric.envelope (Numeric.inputCap (8*N) V))

theorem xLimit_poly (L D : ℕ) : Poly (xLimit L D) := by
  have v := basePrice_poly (scaleCost L) D
  have u := (Poly.constant 8).mul Poly.linear
  exact v.mul (((Poly.constant 10).mul u).mul
    (at_size Numeric.envelope_poly (Numeric.inputCap_poly u v)))

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def xBill :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  (Ports.inputs b).slots.size *
    Numeric.tableBill R.1 (Initial.pos_order R) (Initial.fit_order R).2.2 n (depth a)

include deg in
theorem xBill_le : h.xBill hl j a i ≤ xLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  have v : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (page_small h hl deg j a i (h.kits hl j a i)).s
  have small : Initial.countSlots n (depth a) ≤ viewBase (scaleCost L) D (8*N) := by
    have p : 0 < SingleRun.Spare.start L n (depth a) :=
      Nat.add_pos_left (Nat.two_pow_pos _) _
    apply le_trans _ v
    erw [Ports.inputs_eq,Packed.layout_slots,Packed.space_eq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos p (Nat.two_pow_pos _))
  obtain ⟨nn,mm⟩ := Sweep.room h.large hd (page_budget h.large a)
  have sz := (order_code (script h.large (depth a) j.val) h.large (by simp)
    b.path.built.hd hu).2.1 i
  have dn : depth a ≤ 8*N := (Nat.le_mul_of_pos_left _ (show 0 < n by have := h.large;omega)).trans
    (Nat.lt_two_pow_self.le.trans (page_budget h.large a))
  exact Nat.mul_le_mul v (Numeric.tableBill_le R h.large b.path.built.hd
    nn dn (sz.trans mm) small)
end Paid
end ThinMatmul.BudgetTransfer.Flat
