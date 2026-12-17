import VectorBranchApply
import VectorBranchPoly
import ChainNearlySlots

/-!
# A graded direct reader in the existing padded space

The first reserved digit leaves one temporary bank. Sharing this
bank keeps the original number of registers and adds one predecessor
to the residue bound. Each sparse layer uses two steps per active
digit value, each with a single unit of grade budget. This gives
a polynomial budget rather than the sharper window estimate.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open PackedRestriction (box box_nd tags_nd)
open PackedFourier (Ticket)
open PackedBranch (Shapes Dots Job Group batches)
open SingleRun (Three columns radix)
open SmoothOrders (Reserved needed lengthAt commonBits)
open SingleRun.Spare (reserved)
open Initial (radius reserve)
open ChainRows (Arrays Limit xStages take_mem insert_eq stage_slots)
open MultiState (schedule_nd)
noncomputable section
open Classical
variable {m n D t H M p s : ℕ}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ a.lists) (small : m ≤ 2^commonBits n)
  (r : Arrays (K res.1)) (I : ℕ) (cost : Limit)

set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

theorem gradedX (hr : r.h = reserved n D)
    (fit : ∀ l ∈ bs, ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ Initial.width n - 1 ∧
      2*(j.p+1) ≤ 2^(n^29))
    (steps : 1 + depth (batches bs) * (radius n * 2) ≤ cost.steps)
    (grade : 1 + depth (batches bs) * (radius n * 2) ≤ cost.grade) :
    xStages b₀ res g pos hl small (Group.direct (K res.1)) r I cost := by
  unfold xStages
  intro l d L J ys z u room _ dst q
  have hn := b₀.hn
  have hd := ColumnX.positive b₀
  have nr : 0 < reserve n D := Nat.mul_pos hd
    (Nat.mul_pos (Population.mesh_size (by omega : 257 ≤ n)).1 (Population.ell_pos n))
  have h : radius n * (radius n^(reserve n D-1)*u) = r.h*u := by
    rw [hr,← Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel nr]
    rfl
  let digit := finProdFinEquiv.trans (finCongr h)
  have wide : 0 < Initial.width n := by unfold Initial.width; positivity
  have read := (Compiled.byResidue (hm:=res.1) g fit J pos).1
  have capacity := stage_slots b₀ bs V U I u room
  rw [← Nat.sub_add_cancel wide]
  refine Buffer.on_grid (by omega : 0 < n) hd r.dx (schedule_nd ..) (tags_nd ..) digit dst q z _
    ?_ capacity steps grade
  intro j _ wire
  let left := box (L 2) d
  let right := box (L 1) d
  exact read.loader (SingleRun.radix_size n).1 (schedule_nd ..) z
    (PackedBranch.unpack l left right)
    (take_mem l left right _) (insert_eq l left right (box_nd ..) (box_nd ..) (radix n) 0) j wire

end
end ThinMatmul.IntegralAlgebra.VectorBranch
