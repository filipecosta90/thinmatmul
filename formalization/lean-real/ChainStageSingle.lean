import ChainStageStack

/-! A group of arbitrary adaptive blocks needs just one additional
loading wire. Each block is tested on a single selected rank word
and an arbitrary terminal vector. The masks and held-rank conditions
are consequences of the actual returned-coordinate indexing. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open PackedRestriction (Slot Dimensions Wire wires tags tags_nd box)
open PackedReserve (Within)
open PackedHistory (Batch all)
open PackedFourier (Ticket auxOn played)
open PackedBranch (Shapes Dots Job Group batches config times volume finalDots)
open SingleRun (Three columns radix)
open SingleRun.Spare (reserved)
open SmoothOrders (Reserved needed lengthAt paddedAt commonBits)
open IntegralAlgebra.ColumnX (grid padded)
open IntegralAlgebra.BodyColumns (Grid)
open Body (wiresOf staged)
open PackedDigit (cross cross_length)
open MultiState (schedule schedule_nd Shape)
open scoped Classical
noncomputable section
variable {m n D I Q t H M p s : ℕ} {hm : 0 < m}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ a.lists) (small : m ≤ 2^commonBits n)
  (reader : Group.Reader (K res.1))

def quotient (n I : ℕ) (bs : List (List Job)) :=
  I/(wiresOf (radix n) (batches bs) (grid n (batches bs)) (columns (radix n) (batches bs))).length

def Prefix.Within (fee : List Job → Limit) (bs : List (List Job)) (cost : Limit) :=
  let used := Prefix.bill fee bs + wiring
  used.steps ≤ cost.steps ∧ used.grade ≤ cost.grade ∧ used.power ≤ cost.power

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem Prefix.from_blocks {P : ℕ} (r : Arrays (K res.1)) (hr : r.h = reserved n D)
    (I : ℕ) (fee : List Job → Limit) (cost : Limit)
    (enough : Prefix.Within fee bs cost)
    (ok : Prefix.Blocks n D 7 P (n^29) r.sx fee reader (quotient n I bs) pos g) :
    xStages b₀ res g pos hl small reader r I cost P := by
  unfold xStages
  intro l d L J ys z u room _
  rw [hr]
  intro dst q
  let p := place (schedule I (V 2) (V 1) (Shape.x ∘ U)) r.sx r.dx room
  let a := subarray (R:=grid n l) (d:=d) (tags (radix n) l) p
  have h := ok.group.stages z (SingleRun.radix_size n).1 (box (L 2) d) (box (L 1) d)
    (PackedRestriction.box_nd ..) (PackedRestriction.box_nd ..) a dst q
  obtain ⟨code,run⟩ := h
  refine ⟨⟨code.fs,code.depth.trans enough.1,code.power.trans enough.2.2,code.bits,?_⟩,run⟩
  intro e
  obtain ⟨q,hq,le⟩ := code.grade e
  exact ⟨q,hq,le.trans enough.2.1⟩

end
end ThinMatmul.ChainRows
