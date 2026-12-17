import PlaceWireChain
import LedgerRoots
import FullStation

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

def perWire (i : ℕ) := readFee i 0

def wireMax (L D N : ℕ) := 8*N + viewBase (scaleCost L) D (8*N)

def wireLimit (L D N : ℕ) :=
  let W := wireMax L D N
  W * (9*W * groupMax W (pageMaximum perWire (8*N)))

theorem wireLimit_poly (L D : ℕ) : Poly (wireLimit L D) := by
  have a := (Poly.constant 8).mul Poly.linear
  have b := a.add (basePrice_poly (scaleCost L) D)
  have e : Poly perWire := readFee_poly (Poly.constant 0)
  exact b.mul (((Poly.constant 9).mul b).mul (groupMax_poly b (pageMaximum_poly e a)))

noncomputable def wirePrice (b : Packed L T plain) :=
  (Initial.matrixRows L n d).size *
   journey b.path.built.path (SingleRun.Spare.start L n d) (RunLoans.initial L d)

theorem wirePrice_le (b : Packed L T plain) {w : needed n T.lists → ℕ}
    (R : Reserved n (2^maxBits n) (lengthAt n T.lists) p m w)
    (hn : n ≤ 8*N) (slots : (Initial.matrixRows L n d).size ≤ viewBase (scaleCost L) D (8*N)) :
    wirePrice b ≤ wireLimit L D N := by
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
  have c : readFee n 0 ≤ pageMaximum perWire (8*N) :=
    Finset.le_sup (f:=perWire) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have paid := chain_le b R (PackedBranch.Group.direct _) .done
    (v:=b.tickets) b.path.built.path rfl hn' slots' c
  exact Nat.mul_le_mul slots' (paid.trans (Nat.mul_le_mul_right _ size))

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

noncomputable def wires (N : ℕ) : Price n t N := fun j a _ =>
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  wirePrice (plan hl hd hu (h.job j.val j.property _ hd hu))

include deg in
theorem wires_page (j : Aspect n t) (a : PageIndex n N) (i : choices n) :
    h.wires hl N j a i ≤ wireLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  have slots : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (page_small h hl deg j a i (h.kits hl j a i)).s
  rw [Ports.inputs_eq] at slots
  have nN := (Sweep.room h.large hd (page_budget h.large a)).1
  exact wirePrice_le b R nN slots

include deg in
theorem wires_le (N : ℕ) : (h.wires hl N).total ≤ volumeFee (wireLimit L D) N :=
  Price.bounded _ h.large (h.wires_page hl deg)

end Paid
end ThinMatmul.BudgetTransfer.Flat
