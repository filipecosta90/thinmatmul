import ResidueFinishXCRTPrice

/-! Aggregate charges for producing the two Fourier boundary permutations
for every occurrence in the trace, with no sharing between groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Cascade.Compile (Poly)
open SingleRun
open Population (ell)
variable {m n D M s v w : ℕ}

def crtMax (v w : ℕ) := 36*v * prepPrice (v^2456) (v^5) w

theorem crt_poly {f g : ℕ → ℕ} (x : Poly f) (y : Poly g) :
    Poly (fun i => crtMax (f i) (g i)) :=
  ((Poly.constant 36).mul x).mul (prep_poly (x.power 2456) (x.power 5) y)

theorem crt_bound (a : Three n D M) (hn : 513 ≤ n) (hu : D ≤ n^5)
    (scale : n ≤ v) (slots : s ≤ w) (sm : m ≤ v^2456) :
    a.lists.length * prepPrice m D s ≤ crtMax v w := by
  have cap := ColumnX.groups (show 257 ≤ n by omega) a
  have groups : a.lists.length ≤ 36*v :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Population.ell_pos n))).trans
      (cap.trans (Nat.mul_le_mul_left _ scale))
  exact Nat.mul_le_mul groups (prep_mono sm (hu.trans (Nat.pow_le_pow_left scale 5)) slots)

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric

namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open IntegralAlgebra.Modular.Expr.Select
open Cascade.Compile (Poly)
open private page_small viewOf from WindowReceipt
variable {n t L D N : ℕ}


def crtLimit (L D N : ℕ) :=
  Numeric.crtMax (8*N) (viewBase (scaleCost L) D (8*N))

theorem crtLimit_poly (L D : ℕ) : Poly (crtLimit L D) :=
  Numeric.crt_poly ((Poly.constant 8).mul Poly.linear) (basePrice_poly _ _)

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def crtBill :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let z := script h.large (depth a) j.val
  z.lists.length * Numeric.prepPrice (IntegralPlain.chosen z i) (depth a) (Ports.inputs b).slots.size

include deg in
theorem crtBill_le : h.crtBill hl j a i ≤ crtLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let z := script h.large (depth a) j.val
  have mm := (order_code z h.large (by simp) b.path.built.hd hu).2.1 i
  exact Numeric.crt_bound z h.large hu
    (Sweep.room h.large hd (page_budget h.large a)).1
    (page_small h hl deg j a i (h.kits hl j a i)).s
    (mm.trans (Sweep.room h.large hd (page_budget h.large a)).2)

end Paid
end ThinMatmul.BudgetTransfer.Flat
