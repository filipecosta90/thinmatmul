import LedgerRoots
import AddressChartPath
import ResidueFinishXShortPaid
import PlaceWireTransportLedger
import LedgerRoute
import ResidueFinishXCRTPaid
import GradeGridPaid
import ResidueFinishXFramePaid
import AddressPricePaid
import WindowFullReceipt

/-! Sum the cost of preparing the X frames and grades, the column
transforms, the two kinds of address tables, the history scans and
the lossless binary file. Every retained prime pays these charges.
A bound can include a second traversal of an already computed table. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders Cascade.Compile
variable {n N L t D : ℕ}

def recordLimit (L D N : ℕ) :=
  (initialLimit L D N + fullLimit (scaleCost L) D (8*N)) +
  (addressLimit N + xLimit L D N) + (columnLimit L D N + shortLimit L D N + crtLimit L D N) +
  (transportLimit L D N + rowLimit L D N + 2 * chartLimit L D N)

theorem recordLimit_poly (L D : ℕ) : Poly (recordLimit L D) :=
  ((((initialLimit_poly _ _).add (pageFull_poly _ _)).add
    (addressLimit_poly.add (xLimit_poly L D))).add
    (((columnLimit_poly L D).add (shortLimit_poly L D)).add (crtLimit_poly L D))).add
    (((transportLimit_poly L D).add (rowLimit_poly L D)).add ((Poly.constant 2).mul (chartLimit_poly L D)))

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

noncomputable def records (N : ℕ) : Price n t N := fun j a i =>
  (h.rootCharge hl j a i + (h.fullReceipt hl deg j a i (h.kits hl j a i)).val.2) +
  (h.addressBill hl j a i + h.xFrameBill hl j a i) +
  (h.columnBill hl j a i + h.shortBill hl j a i + h.crtBill hl j a i) +
  (h.transportBills hl N j a i + h.rowBill hl j a i + 2 * h.chartBill hl j a i)

theorem records_page (j : Aspect n t) (a : PageIndex n N) (i : choices n) :
    h.records hl deg N j a i ≤ recordLimit L D N := by
  have root := Nat.add_le_add (h.rootCharge_le hl deg j a i)
    (h.fullReceipt hl deg j a i (h.kits hl j a i)).property.2.1
  have tables := Nat.add_le_add (h.addressBill_le hl j a i) (h.xFrameBill_le hl deg j a i)
  have columns := Nat.add_le_add (h.columnBill_le hl deg j a i) (h.shortBill_le hl deg j a i)
  have columns := Nat.add_le_add columns (h.crtBill_le hl deg j a i)
  obtain ⟨_,eq,paid,_⟩ := h.rowSetup hl deg j a i
  have branch := Nat.add_le_add (Nat.add_le_add (h.transport_page hl deg j a i) (eq.ge.trans paid))
    (Nat.mul_le_mul_left 2 (h.chartBill_le hl deg j a i))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add root tables) columns) branch

theorem records_le (N : ℕ) :
    (h.records hl deg N).total ≤ volumeFee (recordLimit L D) N :=
  Price.bounded _ h.large (h.records_page hl deg)

end Paid
end ThinMatmul.BudgetTransfer.Flat

