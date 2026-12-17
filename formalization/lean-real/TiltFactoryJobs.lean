import TiltFactoryPaid
import WindowCombined
import SeedSupply

/-! Compile each actual window of the three chronological runs, and
include the initial root transform on the same physical arrays. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 2400000
set_option cleanup.letToHave false

namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open IntegralAlgebra SmoothOrders SingleRun ShortListScale IntegerChoice
open PackedBranch.Parallel (Flow)
open LiveCap.Computed
open ChainRows
variable {n d L M : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}
  (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (g : Marks hn d L j M) (i : choices n)

abbrev code := reserve (M:=M) (hn:=hn) (j:=j) hd hu i
noncomputable abbrev crop :=
  Flow.Crop.reader (LiveCap.Inventory.select (code (j:=j) (hn:=hn) (M:=M) hd hu i).1 hn
    (choice j M))

abbrev Kits :=
  Body (plan hl hd hu g) (code hd hu i) (crop hd hu i) (scaleCost L) ×
    Start (plan hl hd hu g) (code hd hu i) (scaleCost L)

def kits : Kits hl hd hu g i := by
  let b := plan hl hd hu g
  let R := code (hn:=hn) (j:=j) (M:=M) hd hu i
  let pick : Flow.Crop.Selector (K R.1) := LiveCap.Inventory.select R.1 hn (choice j M)
  have cap : 2*(36*1001+120100)+8 ≤ scaleCost L/2 := by unfold scaleCost; omega
  have orders := order_code (trace hn d j M) hn ((choice j M).hm n) b.path.built.hd hu
  have small := orders.2.1 i
  have charge := orders.2.2.1 i
  let jobs : b.CompiledGroups R (Flow.Crop.reader pick) (2^(1001*d))
      (Packed.due n d 1001 (paddedAt (padding (trace hn d j M) i))) (n^210) := by
    intro s bs F G group member I seen reg issued
    exact b.materialize R small (M:=1001) le_rfl (timed hl hd hu g)
      (Storage.stamped hn b.path.built.hd hu (choice j M)) group member I seen reg issued
  exact ⟨b.compose R pick (b.launch R pick (C:=scaleCost L) (by omega)
    (Nat.pow_le_pow_right (by omega) (by omega)) jobs)
    (b.chain_paid _ charge (fun _ => stageLimit n 1001) le_rfl cap
    (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩)),startRows b R _⟩

include hl hd hu g i in
theorem room : Initial.width n ≤ n^(scaleCost L) := by
  let b := plan hl hd hu g
  exact (Initial.final_cost (L:=L) (trace hn d j M) hn ((choice j M).hm n) b.path.built.hd hu
    (show 110 ≤ scaleCost L by unfold scaleCost;omega) (code (j:=j) (hn:=hn) (M:=M) hd hu i)).1

end ThinMatmul.BudgetTransfer.Flat.Tilt
