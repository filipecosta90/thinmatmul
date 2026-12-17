import FullGenerator
import ResiduePaid
import WindowBitReceipt

/-! Run the actual route, export the prescribed sparse tables, and
charge the route log, signed Y/Z files and table traversal on the same retained page.
The payload produced is identical to the unmetered archive. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders Cascade.Compile
variable {n N L t D : ℕ}

open Cascade.Compile.Guarded

def primeCost (L D N : ℕ) := pathLimit N + exportLimit N + bitLimit (scaleCost L) D (8*N)
theorem primeCost_poly (L D : ℕ) : Poly (primeCost L D) :=
  (pathLimit_poly.add exportLimit_poly).add (pageBits_poly _ _)

variable (h : Paid n t L) (hl : 184921 ≤ L)
  (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

def Paid.batch (N : ℕ) : Batch n t L N where
  paid := h
  large := hl
  run j a i :=
    let data := h.bitReceipt hl deg j a i (h.kits hl j a i)
    (data.val.1,h.pathBill hl j a i + h.vectorBill hl j a i + data.val.2)

theorem Paid.batch_le (j : Aspect n t) (a : PageIndex n N) (i : choices n) :
    ((h.batch hl deg N).run j a i).2 ≤ primeCost L D N :=
  Nat.add_le_add (Nat.add_le_add (h.pathBill_bound hl j a i) (h.vectorBill_le hl j a i))
    (h.bitReceipt hl deg j a i (h.kits hl j a i)).property.2.2.1

theorem Paid.batch_eq (N : ℕ) :
    (h.batch hl deg N).input = h.archive hl N := by
  apply congrArg (fun u => (⟨h.ready hl,hl,u⟩ : Input n t L N))
  funext j a i
  exact (h.bitReceipt hl deg j a i (h.kits hl j a i)).property.1

end ThinMatmul.BudgetTransfer.Flat

