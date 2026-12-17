import PlaceWireItinerary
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
open ChainRows.Prefix.HistoryCost.WireCost.Transport
open Cascade.Compile (Poly)
open private page_small viewOf from WindowReceipt
variable {n t L D N d μ m p W : ℕ} {plain : Bool} {T : SingleRun.Three n d μ}

def transfer (n : ℕ) := factors n + Pool.pathPrice n

def carryLimit (L D N : ℕ) :=
  let W := wireMax L D N
  pageMaximum (Transport.startPrice L) (8*N) +
    (9*W * Transport.cap W (pageMaximum transfer (8*N)) + 16*(9*W)+2)

theorem carryLimit_poly (L D : ℕ) : Poly (carryLimit L D) := by
  have a := (Poly.constant 8).mul Poly.linear
  have b := a.add (basePrice_poly (scaleCost L) D)
  have e : Poly transfer := factors_poly.add Pool.pathPrice_poly
  have r := (Poly.constant 9).mul b
  have u := r.mul (Transport.cap_poly b (pageMaximum_poly e a))
  exact (pageMaximum_poly (Transport.startPrice_poly L) a).add
    ((u.add ((Poly.constant 16).mul r)).add (Poly.constant 2))

noncomputable def carryPrice (b : Packed L T plain) :=
  (Transport.headers L n d b.path.built.path).bits

theorem carryPrice_le (b : Packed L T plain) {w : needed n T.lists → ℕ}
    (R : Reserved n (2^maxBits n) (lengthAt n T.lists) p m w)
    (hn : n ≤ 8*N) (slots : (Initial.matrixRows L n d).size ≤ viewBase (scaleCost L) D (8*N)) :
    carryPrice b ≤ carryLimit L D N := by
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
  have h₀ : Pool.perLeg n ≤ Pool.pathPrice n :=
    (Nat.le_mul_of_pos_left _ (show 0 < 3 by decide)).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 9*n by omega))
  have c : factors n + Pool.perLeg n ≤ pageMaximum transfer (8*N) :=
    (Nat.add_le_add_left h₀ _).trans (Finset.le_sup (f:=transfer)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have paid := walk_le b R (PackedBranch.Group.direct _) .done
    (v:=b.tickets) b.path.built.path rfl hn' slots' c
  have seed := (Transport.initial_le L b.path.built.hn b.path.built.hu).trans
    (Finset.le_sup (f:=Transport.startPrice L) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  rw [carryPrice,Transport.headers_cost]
  exact Nat.add_le_add seed (Nat.add_le_add_right
    (Nat.add_le_add (paid.trans (Nat.mul_le_mul_right _ size)) (Nat.mul_le_mul_left 16 size)) 2)

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

noncomputable def carryBills (N : ℕ) : Price n t N := fun j a _ =>
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  carryPrice (plan hl hd hu (h.job j.val j.property _ hd hu))

include deg in
theorem carryBills_page (j : Aspect n t) (a : PageIndex n N) (i : choices n) :
    h.carryBills hl N j a i ≤ carryLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  have slots : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (page_small h hl deg j a i (h.kits hl j a i)).s
  rw [Ports.inputs_eq] at slots
  have nN := (Sweep.room h.large hd (page_budget h.large a)).1
  exact carryPrice_le b R nN slots

include deg in
theorem carryBills_le (N : ℕ) : (h.carryBills hl N).total ≤ volumeFee (carryLimit L D) N :=
  Price.bounded _ h.large (h.carryBills_page hl deg)

end Paid

def transportLimit (L D N : ℕ) := sourceLimit L D N + carryLimit L D N

theorem transportLimit_poly (L D : ℕ) : Poly (transportLimit L D) :=
  (sourceLimit_poly L D).add (carryLimit_poly L D)

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

noncomputable def transportBills (N : ℕ) : Price n t N :=
  fun j a i => h.sourceBills hl N j a i + h.carryBills hl N j a i

include deg in
theorem transport_page (j : Aspect n t) (a : PageIndex n N) (i : choices n) :
    h.transportBills hl N j a i ≤ transportLimit L D N :=
  Nat.add_le_add (h.source_page hl deg j a i)
    (h.carryBills_page hl deg j a i)

include deg in
theorem transport_le (N : ℕ) :
    (h.transportBills hl N).total ≤ volumeFee (transportLimit L D) N :=
  Price.bounded _ h.large (h.transport_page hl deg)

end Paid
end ThinMatmul.BudgetTransfer.Flat
