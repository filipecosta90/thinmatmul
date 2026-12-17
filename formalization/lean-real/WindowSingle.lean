import WindowXRun
import WindowPoint
import WindowXStack
import WindowXGroup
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

variable {m n D I Q t H M p s : ℕ} {hm : 0 < m}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ a.lists) (small : m ≤ 2^commonBits n)
  (reader : Group.Reader (K res.1))


attribute [local csimp] Prefix.settle_eq LiveCap.Computed.Storage.returned_compiled
set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
@[macro_inline] def Prefix.fromRuns {P : ℕ} (r : Arrays (K res.1)) [DecidableEq r.X] (hr : r.h = reserved n D)
    (I : ℕ) (fee : List Job → Limit) (cost : Limit)
    (enough : Prefix.Within fee bs cost)
    (ok : Prefix.RunsBlocks n D 7 P (n^29) r.sx fee reader (quotient n I bs) pos g) :
    xRuns b₀ res g pos hl small reader r I cost P := by
  unfold xRuns
  intro l d L J ys z u room _
  rw [hr]
  intro dst q
  let addr : Ports (padded n D*u) (schedule I (V 2) (V 1) (Shape.x ∘ U)) r.X :=
    serial ((Schedule.fin _).pair (keys _)) r.sx ⟨place _ r.sx r.dx room⟩
  let dst0 := subarray (R:=grid n l) (d:=d) (tags (radix n) l) addr
  let run := (RunsBlocks.group g ok).stages z (placeX b₀ res hl) (placeX_eq b₀ res hl small)
    (SingleRun.columns_spec.mpr le_rfl) (SingleRun.radix_size n).1 dst0 dst q
  have code := run.property.1
  refine ⟨run.val,⟨code.depth.trans enough.1,code.power.trans enough.2.2,code.bits,?_⟩,run.property.2⟩
  intro e
  obtain ⟨q,hq,rq,le⟩ := code.grade e
  exact ⟨q,hq,rq,le.trans enough.2.1⟩
end ThinMatmul.ChainRows
