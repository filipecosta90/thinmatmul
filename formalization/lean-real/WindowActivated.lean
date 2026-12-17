import WindowStamped
import SeedEngine
import WindowXRecipe
import WindowSingle

/-! Each actual block uses the page corresponding to its two endpoint
shapes. Computation of the inventory, ranks and wiring uses the marked
interval recovered at that block, even in later adaptive groups. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.LiveCap.Computed
open IntegralAlgebra
open PackedBranch (Job Shapes Dots Pools Plan Group Pooled batches)
open PackedBranch.Parallel (Flow)
open ChainRows Prefix
open SmoothOrders (commonBits)
open Population (ell)
open SingleRun.Spare (reserved)
attribute [local csimp] Storage.returned_compiled
attribute [local csimp] Runtime.storage_eq Runtime.updates

variable {n d s I m H P : ℕ} {hn : 513 ≤ n} {z : Adaptive} {plain : Bool}
    {V : Dots} {F G U W : Shapes s} {bs : List (List Job)}
    {A : Type} {sa : Schedule A} {hm : 0 < m}

def compileBlocks [DecidableEq A] (pick : PackedBranch.Parallel.Flow.Crop.Selector (K hm))
    (hn : 513 ≤ n) (hd : d ≤ n^5) (order : m ≤ 2^commonBits n)
    (hs : sa.entries.Nodup) (wide : Machine.width n ≤ P) (pos : 0 < H) :
    {bs : List (List Job)} → {V : Dots} → {U W : Shapes s} → (g : Group s H bs V U W) →
    (∀ {jobs : List Job} {F G : Shapes s} {x : Pools} {V : Dots}
      {before after : List (List Job)} (q : Plan s jobs F G) (ok : Pooled jobs H V x),
      AtBlock q ok g before after → Machine.Space.TrimmedBlock n d (PackedBranch.Parallel.Flow.Crop.reader pick) I pos q ok) →
    RunsBlocks n d 7 P (n^29) sa (blockLimit n 39) (PackedBranch.Parallel.Flow.Crop.reader pick) I pos g
  | _,_,_,_,.done,_ => .unit
  | _,_,_,_,.step q x ok tail,build =>
    (Machine.Space.fromRecipe hn hd order hs wide (build q ok (.head tail)),
     compileBlocks pick hn hd order hs wide pos tail (fun q' ok' h => build q' ok' (.next q x ok tail h)))

theorem quotient_pos (n I : ℕ) {bs : List (List Job)}
    (h : 0 < SingleRun.issued n I (batches bs)) : 0 < quotient n I bs := by
  rw [SingleRun.issued] at h
  rw [quotient,Body.wiresOf,PackedDigit.cross_length,PackedRestriction.tags_length,
    PackedRestriction.wire_count]
  exact Nat.pos_of_mul_pos_left h

end ThinMatmul.LiveCap.Computed

namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows Prefix IntegralAlgebra
open PackedBranch (Job Shapes Group batches)
open PackedBranch.Parallel (Flow)
open PackedFourier (loan)
open LiveCap LiveCap.Computed
open SmoothOrders (commonBits)
open LiveCap.Inventory (select)
variable {n d L m t : ℕ} {hn : 513 ≤ n} {z : Adaptive} {plain : Bool}
    {hm : 0 < m} {U W : Shapes t} {bs : List (List Job)}
    (b : Packed L (Adaptive.traces hn d z) plain)

attribute [local csimp] Storage.returned_compiled Runtime.storage_eq Runtime.updates
def compileX (stamp : Stamped z b.path.built.path) (small : m ≤ 2^commonBits n)
    (g : Group t (n^50) bs (loan t n) U W) (I : ℕ)
    (seen : Occurs g b.path.built.path) (copies : 0 < SingleRun.issued n I (batches bs))
    (pos : 0 < n^50) :
    RunsBlocks n d 7 (n^210) (n^29) (b.arrays hm).sx (blockLimit n 39)
      (Flow.Crop.reader (select hm hn z)) (quotient n I bs) pos g := by
  letI : DecidableEq (b.arrays hm).X := inferInstanceAs (DecidableEq (Initial.MatrixSlot L n d))
  refine compileBlocks (select hm hn z) hn b.path.built.hu small (b.arrays hm).dx (fan_of_wide hn) pos g ?_
  intro jobs F G x V before after q ok atq
  let u := siteAt b stamp seen atq
  exact LiveChart.rendered hm u.val u.property pos ok _ (quotient_pos n I copies)
end ThinMatmul.BudgetTransfer.Packed
