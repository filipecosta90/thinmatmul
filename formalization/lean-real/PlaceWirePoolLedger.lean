import PlaceWirePoolTicket

/-! Sum all three pool computations over the actual catalog. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool
open Cascade.Compile (Poly)

theorem pathPrice_poly : Poly pathPrice := by
  have c := Poly.constant
  have n := Poly.linear
  have s := n.power 100
  have p := n.power 2
  have t := (c 2).mul (n.power 5)
  have a : Poly loanLimit := ((c 29).mul (n.mul ((n.add (c 1)).power 3))).mul t
  have z := ((c 2).mul n)
  have e := (a.add ((n.power 50).mul z)).add (p.mul s)
  have w : Poly rangeLimit :=
    (((((p.add (p.mul s)).add s).add e).add (n.add (n.mul (c 50)))).add
      ((c 2).add ((c 2).mul a)))
  have u := ((c 16).mul (((w.add w).add (c 8)).power 2)).add (c 16)
  have f := (u.add ((c 128).mul (((((w.add w).add w).add w).add (c 16)).power 2))).add (c 4)
  have h := (((c 2).mul s).add ((c 5).mul (n.power 6))).add z
  have v := ((n.add t).add a).add (c 64)
  have k : Poly perLeg := ((((c 4).add (h.mul f)).add ((c 4).add (a.mul u))).add
    ((c 4).add ((c 50).mul u))).add ((c 64).mul (v.power 3))
  exact ((c 9).mul n).mul ((c 3).mul k)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool

namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open ChainRows.Prefix.HistoryCost.WireCost.Pool
open Cascade.Compile (Poly)
variable {n N L t D : ℕ}

def sourceLimit (L D N : ℕ) := outerLimit L D N + pageMaximum pathPrice (8*N)

theorem sourceLimit_poly (L D : ℕ) : Poly (sourceLimit L D) :=
  (outerLimit_poly L D).add (pageMaximum_poly pathPrice_poly ((Poly.constant 8).mul Poly.linear))

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

noncomputable def sourceBills (N : ℕ) : Price n t N := fun j a i =>
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let b := plan hl hd hu (h.job j.val j.property _ hd hu)
  h.outerBills hl N j a i + totalCharge b

include deg in
theorem source_page (j : Aspect n t) (a : PageIndex n N) (i : choices n) :
    h.sourceBills hl N j a i ≤ sourceLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let b := plan hl hd hu (h.job j.val j.property _ hd hu)
  have nN := (Sweep.room h.large hd (page_budget h.large a)).1
  exact Nat.add_le_add (h.outer_page hl deg j a i)
    ((totalCharge_le b).trans
      (Finset.le_sup (f:=pathPrice) (Finset.mem_range.mpr (Nat.lt_succ_of_le nN))))

include deg in
theorem source_le (N : ℕ) :
    (h.sourceBills hl N).total ≤ volumeFee (sourceLimit L D) N :=
  Price.bounded _ h.large (h.source_page hl deg)

end Paid
end ThinMatmul.BudgetTransfer.Flat
