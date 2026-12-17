import WindowRuns
import WindowMatrix
import WindowActivated
import WindowXSelected
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra
open scoped ThinMatmul.ChainRows.MoverEq
open PackedBranch (Group Job Shapes batches)
open PackedBranch.Parallel (Flow)
open PackedFourier (loan)
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt)
open LiveCap LiveCap.Computed
open LiveCap.Inventory (select)
attribute [local csimp] ChainRows.Runtime.updates Runtime.storage_eq Storage.returned_compiled
variable {plain : Bool} {n d M L m p : ℕ} {hn : 513 ≤ n} {z : Adaptive}
  (b : Packed L (Adaptive.traces hn d z) plain)
  {w : needed n (Adaptive.traces hn d z).lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n (Adaptive.traces hn d z).lists) p m w)
  (small : m ≤ 2^commonBits n)

def materializeX (hM : 1001 ≤ M) (stamp : Stamped z b.path.built.path)
    {s : ℕ} {bs : List (List Job)} {U W : Shapes s}
    (g : Group s (n^50) bs (loan s n) U W) (hl : batches bs ∈ (Adaptive.traces hn d z).lists)
    (I : ℕ) (seen : Occurs g b.path.built.path)
    (copies : 0 < SingleRun.issued n I (batches bs)) (pos : 0 < n^50) :
    xRuns b.path.built R g pos hl small (Flow.Crop.reader (select R.1 hn z)) (b.arrays R.1)
      I (stageLimit n M) (n^210) := by
  letI : DecidableEq (b.arrays R.1).X := inferInstanceAs (DecidableEq (Initial.MatrixSlot L n d))
  let u := b.compileX (hm:=R.1) stamp small g I seen copies pos
  exact Prefix.fromChoice b.path.built R g pos hl small (select R.1 hn z)
    (b.arrays R.1) rfl I _ _ (Prefix.within (A:=39) (M:=M) b seen (by omega)) u

def materialize (hM : 1001 ≤ M) (timed : Timed z b.path.built.path)
    (stamp : Stamped z b.path.built.path) :
    b.CompiledGroups R (Flow.Crop.reader (select R.1 hn z))
      (2^(M*d)) (due n d M (paddedAt w)) (n^210) := by
  letI : DecidableEq (b.arrays R.1).X := inferInstanceAs (DecidableEq (Initial.MatrixSlot L n d))
  letI : DecidableEq (Prepared.RootSlot L n b.roots) :=
    fun x y => decidable_of_iff _ (IntegralAlgebra.RootSteps.numeral (Prepared.startConfig L n b.roots) _).injective.eq_iff
  letI : DecidableEq (b.arrays R.1).Y :=
    inferInstanceAs (DecidableEq (Fin (SingleRun.Spare.reserved n d) × Prepared.RootSlot L n b.roots))
  letI : DecidableEq (b.arrays R.1).Z :=
    inferInstanceAs (DecidableEq (Fin (SingleRun.Spare.reserved n d) × Prepared.RootSlot L n b.roots))
  intro s bs U W g hl I seen _ copies
  let pos : 0 < n^50 := Nat.pow_pos (by omega)
  have good := ((Adaptive.traces hn d z).each (by omega) b.path.built.hm b.path.built.hd b.path.built.hu hl).1
  let start := b.materializeX R small hM stamp g hl I seen copies pos
  let v := b.vectors R small hM timed g hl I seen pos
  have fan := (Initial.width_bound hn).trans
    (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 31 ≤ 210))
  exact Arrays.windowProgram b.path.built R g pos hl small (Flow.Crop.reader (select R.1 hn z))
    (b.arrays R.1) (b.width hM) (stageLimit n M) good rfl fan start v.1 v.2

end ThinMatmul.BudgetTransfer.Packed
