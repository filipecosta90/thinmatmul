import SeedLaunch
import SeedWhole
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows GroupSize
open IntegralAlgebra (K Prepared padded_group)
open SmoothOrders (Reserved lengthAt maxBits needed)
open PackedFourier (Ticket trace)
open SingleRun (Three)
open PackedBranch.Parallel (Flow)
open scoped ThinMatmul.ChainRows.MoverEq
attribute [local csimp] Runtime.updates Runtime.returned Runtime.paid Runtime.run_eq Runtime.width_eq Runtime.storage_eq
variable {μ : ℕ} {plain : Bool}
variable {n d L C Q m p : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (pick : Flow.Crop.Selector (K R.1))

def assemble {fee : Ticket → Limit} (ok : b.Pending R pick C (n^C) Q (bitCap n C) fee) :
    Σ (i : (b.arrays R.1).Placed (b.source R)) (j : (b.arrays R.1).Placed (finalTensor (L:=L) R)),
      {t : Arrays.Triple (b.arrays R.1) (n^C) Q // Arrays.Runs t n d C (bitCap n C)
        (bill fee b.tickets + wiring) i j (b.body R (Flow.Crop.reader pick))} := by
  letI : DecidableEq (b.arrays R.1).X := inferInstanceAs (DecidableEq (IntegralAlgebra.Initial.MatrixSlot L n d))
  letI : DecidableEq (Prepared.RootSlot L n b.roots) := fun x y => decidable_of_iff _ (IntegralAlgebra.RootSteps.numeral (Prepared.startConfig L n b.roots) _).injective.eq_iff
  letI : DecidableEq (b.arrays R.1).Y := inferInstanceAs (DecidableEq (Fin (SingleRun.Spare.reserved n d) × Prepared.RootSlot L n b.roots))
  letI : DecidableEq (b.arrays R.1).Z := inferInstanceAs (DecidableEq (Fin (SingleRun.Spare.reserved n d) × Prepared.RootSlot L n b.roots))
  let g := b.path.built
  let I := SingleRun.Spare.start L n d
  let V := RunLoans.initial L d
  let row := Prepared.balance b.paid b.path.matchJobs
  have copies : IntegralAlgebra.activeCopies L a ≤ SingleRun.run n I (trace b.tickets) := by
    unfold tickets
    rw [g.agrees]
    exact le_rfl
  exact Assemble.full g.path (by have := g.hn; omega)
    (fun l h => (a.each (by have := g.hn; omega) g.hm g.hd g.hu (b.belongs l h)).1)
    (fun l h => padded_group R l (b.belongs l h)) pick I V b.regular
    copies (row 1) (row 2) (row 0) g.live (b.room R) ok
end ThinMatmul.BudgetTransfer.Packed
