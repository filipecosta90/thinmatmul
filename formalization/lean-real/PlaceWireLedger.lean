import PlaceWireLaneChain
/-! Charge the actual page sequence including repeated aspect,
depth and modulus selections. The matrix-slot factor allows a fresh
execution for each physical destination. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6700

namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open ChainRows ChainRows.Prefix.HistoryCost.WireCost
open PackedFourier (trace)
open Cascade.Compile (Poly)
open private page_small viewOf from WindowReceipt
variable {n t L D N d μ m p W : ℕ} {plain : Bool} {T : SingleRun.Three n d μ}

def laneLimit (L D N : ℕ) :=
  let W := wireMax L D N
  W * (9*W * ceiling W (pageMaximum factors (8*N)))

theorem laneLimit_poly (L D : ℕ) : Poly (laneLimit L D) := by
  have a := (Poly.constant 8).mul Poly.linear
  have b := a.add (basePrice_poly (scaleCost L) D)
  have e : Poly factors := factors_poly
  exact b.mul (((Poly.constant 9).mul b).mul (ceiling_poly b (pageMaximum_poly e a)))

noncomputable def lanePrice (b : Packed L T plain) :=
  (Initial.matrixRows L n d).size *
   laneJourney b.path.built.path (SingleRun.Spare.start L n d) (RunLoans.initial L d)

theorem lanePrice_le (b : Packed L T plain) {w : needed n T.lists → ℕ}
    (R : Reserved n (2^maxBits n) (lengthAt n T.lists) p m w)
    (hn : n ≤ 8*N) (slots : (Initial.matrixRows L n d).size ≤ viewBase (scaleCost L) D (8*N)) :
    lanePrice b ≤ laneLimit L D N := by
  have nn := b.path.built.hn
  have h : 257 ≤ n := by omega
  have eq : trace b.tickets = T.lists := b.path.built.agrees
  have len : b.tickets.length = T.lists.length := by rw [← eq,trace,List.length_map]
  have hn' : n ≤ wireMax L D N := hn.trans (Nat.le_add_right ..)
  have slots' : (Initial.matrixRows L n d).size ≤ wireMax L D N :=
    slots.trans (Nat.le_add_left ..)
  have size : b.tickets.length ≤ 9*wireMax L D N := by
    rw [len]
    exact (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans
      ((packing_length h T).trans (Nat.mul_le_mul_left _
        ((Population.mesh_size h).2.1.trans hn')))
  have c : factors n ≤ pageMaximum factors (8*N) :=
    Finset.le_sup (f:=factors) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have paid := chain_lanes b R (PackedBranch.Group.direct _) .done
    (v:=b.tickets) b.path.built.path rfl hn' slots' c
  exact Nat.mul_le_mul slots' (paid.trans (Nat.mul_le_mul_right _ size))

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

noncomputable def laneBills (N : ℕ) : Price n t N := fun j a _ =>
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  lanePrice (plan hl hd hu (h.job j.val j.property _ hd hu))

include deg in
theorem laneBills_page (j : Aspect n t) (a : PageIndex n N) (i : choices n) :
    h.laneBills hl N j a i ≤ laneLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  have slots : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (page_small h hl deg j a i (h.kits hl j a i)).s
  rw [Ports.inputs_eq] at slots
  have nN := (Sweep.room h.large hd (page_budget h.large a)).1
  exact lanePrice_le b R nN slots

include deg in
theorem laneBills_le (N : ℕ) : (h.laneBills hl N).total ≤ volumeFee (laneLimit L D) N :=
  Price.bounded _ h.large (h.laneBills_page hl deg)

end Paid

def outerLimit (L D N : ℕ) := lookupLimit L D N + laneLimit L D N

theorem outerLimit_poly (L D : ℕ) : Poly (outerLimit L D) :=
  (lookupLimit_poly L D).add (laneLimit_poly L D)

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

noncomputable def outerBills (N : ℕ) : Price n t N :=
  fun j a i => h.lookups hl N j a i + h.laneBills hl N j a i

include deg in
theorem outer_page (j : Aspect n t) (a : PageIndex n N) (i : choices n) :
    h.outerBills hl N j a i ≤ outerLimit L D N :=
  Nat.add_le_add (Nat.mul_le_mul_left 5 (h.wires_page hl deg j a i))
    (h.laneBills_page hl deg j a i)

include deg in
theorem outer_le (N : ℕ) :
    (h.outerBills hl N).total ≤ volumeFee (outerLimit L D) N :=
  Price.bounded _ h.large (h.outer_page hl deg)

end Paid
end ThinMatmul.BudgetTransfer.Flat
