import LiveFast
import WindowLoader
import WindowPlace
import WindowGroup
import SeedDecision
import LiveTimed
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra
open scoped ThinMatmul.ChainRows.MoverEq
open PackedBranch (Group Job Shapes batches)
open PackedBranch.Parallel (Flow)
open PackedFourier (loan)
open SmoothOrders (Reserved lengthAt maxBits needed commonBits)
open PackedRestriction (box box_nd)
open LiveCap LiveChart
open LiveCap.Inventory (select)
attribute [local csimp] ChainRows.Runtime.updates Runtime.storage_eq Recover.update
variable {plain : Bool} {n d M L t m p : ℕ} {hn : 513 ≤ n} {z : Adaptive}
  {bs : List (List Job)} {U W : Shapes t}
  (b : Packed L (Adaptive.traces hn d z) plain)
  {w : needed n (Adaptive.traces hn d z).lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n (Adaptive.traces hn d z).lists) p m w)
  (small : m ≤ 2^commonBits n)

def readings (hM : 1001 ≤ M) (good : Timed z b.path.built.path)
    (g : Group t (n^50) bs (loan t n) U W)
    (J : ℕ) (seen : Occurs g b.path.built.path) (pos : 0 < n^50) :
    Recover.Compiled (2^(M*d)) (n^29)
      (g.read (K R.1) (Flow.Crop.reader (select R.1 hn z)) J pos) := by
  apply Recover.group
  · intro jobs F G x V before after q ok mem
    obtain ⟨u,_,_,mark⟩ := timed_site b good seen mem
    obtain ⟨o,B,auth⟩ := original mark
    obtain ⟨lo,hi,size,_,_⟩ := heights mark o
    exact ⟨_, Front.begin_chosen R.1 mark B auth size pos ok,
      Front.begin_ready R.1 mark B auth size,mark.stable⟩
  · exact fun l hl j hj => (b.routed_room hM seen l hl j hj).1

def vectors (hM : 1001 ≤ M) (good : Timed z b.path.built.path)
    (g : Group t (n^50) bs (loan t n) U W)
    (hl : batches bs ∈ (Adaptive.traces hn d z).lists) (I : ℕ)
    (seen : Occurs g b.path.built.path) (pos : 0 < n^50) :
    yRuns b.path.built R g pos hl small (Flow.Crop.reader (select R.1 hn z)) (b.arrays R.1)
      I (2^(M*d)) (stageLimit n M) ×
    zRuns b.path.built R g pos hl small (Flow.Crop.reader (select R.1 hn z)) (b.arrays R.1)
      I (2^(M*d)) (stageLimit n M) := by
  letI : DecidableEq (Prepared.RootSlot L n b.roots) := fun x y => decidable_of_iff _ (IntegralAlgebra.RootSteps.numeral (Prepared.startConfig L n b.roots) _).injective.eq_iff
  letI : DecidableEq (b.arrays R.1).Y := inferInstanceAs (DecidableEq (Fin (SingleRun.Spare.reserved n d) × Prepared.RootSlot L n b.roots))
  letI : DecidableEq (b.arrays R.1).Z := inferInstanceAs (DecidableEq (Fin (SingleRun.Spare.reserved n d) × Prepared.RootSlot L n b.roots))
  have budget : 1 + VectorBranch.depth (batches bs) ≤ (stageLimit n M).steps := b.steps hM hl
  constructor
  · unfold yRuns
    intro l e L J ys
    dsimp only
    intro u _ _ dst q
    let read := (b.readings R hM good g J seen pos).2.1
    exact read.stages (SingleRun.radix_size n).1 _ (placeY b.path.built R hl)
      (placeY_eq b.path.built R hl small) (SingleRun.columns_spec.mpr le_rfl)
      (box (L 0) e) (box (L 2) e) (box_nd ..) (box_nd ..)
      (fun _ h _ k => MultiTensor.mem_pair h k) budget dst q
  · unfold zRuns
    intro l e L J ys
    dsimp only
    intro u _ _ dst q
    let read := (b.readings R hM good g J seen pos).2.2
    exact read.stages (SingleRun.radix_size n).1 _ (placeZ b.path.built R hl)
      (placeZ_eq b.path.built R hl small) (SingleRun.columns_spec.mpr le_rfl)
      (box (L 1) e) (box (L 0) e) (box_nd ..) (box_nd ..)
      (fun _ h _ k => MultiTensor.mem_pair h k) budget dst q
end ThinMatmul.BudgetTransfer.Packed
