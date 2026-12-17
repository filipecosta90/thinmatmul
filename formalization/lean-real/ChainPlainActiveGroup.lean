import ChainPlainActive

/-! When grades are unnecessary, a common width suffices on all three
legs, and no register space is needed beyond the active copies. -/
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


variable (r : Arrays (K res.1)) (width : BodyColumns.width D ≤ Q) (cost : Limit)
  (good : SingleRun.admissible n (batches bs))
  (hx : plainStages b₀ res g pos hl small reader r I Q cost)
  (hy : yStages b₀ res g pos hl small reader r I Q cost)
  (hz : zStages b₀ res g pos hl small reader r I Q cost)
  (off : r.track = false)

include width hx hy hz off in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem Arrays.ungraded_rank :
    let o := padded_group res (batches bs) hl
    r.Active n D 7 Q Q (n^29) r.h (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
      (g.byRank I pos (SingleRun.radix_size n).1 (SingleRun.columns_spec.mpr le_rfl) good
        (auxOn (radix n) (batches bs) (SingleRun.right n (batches bs)) o.q o.room o.cap)
        reader) := by
  intro o
  let l := batches bs
  have hb := (SingleRun.radix_size n).1
  have full := SingleRun.columns_spec.mpr (Nat.le_refl (columns (radix n) l))
  constructor
  · intro b room size p q
    rw [off]
    exact plain_rank b₀ res g pos hl small reader r width cost good hx b room size p q
  · intro b room size p q
    let z := (BodyColumns.actual b₀ res hl (actual_bits b₀ small)).right (BodyColumns.room res hl) o.cap
    let dst := subarray (R:=grid n l) (d:=columns (radix n) l) (tags (radix n) l) p
    have first := hy b room size dst q
    refine assemble p q z (stageY res g pos reader I) _
      (BodyColumns.runY (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap z)
      (Body.outsideY (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap)
      first ?_
    exact vector_actual (paddedAt w) dst z width
  · intro b room size p q
    let z := (BodyColumns.actual b₀ res hl (actual_bits b₀ small)).out (BodyColumns.room res hl) o.cap
    let dst := subarray (R:=grid n l) (d:=columns (radix n) l) (tags (radix n) l) p
    have first := hz b room size dst q
    refine assemble p q z (stageZ res g pos reader I) _
      (BodyColumns.runZ (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap z)
      (Body.outsideZ (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap)
      first ?_
    exact vector_actual (paddedAt w) dst z width


private theorem ungraded_copies {A : MultiTensor.Tensor (K hm)}
    {Z : ℕ → MultiTensor.Tensor (K hm)} {r : Arrays (K hm)}
    {n D C P Q B h : ℕ} {w : Limit} {i j : ℕ}
    (e : i = j) (d : MultiTensor.Restriction A (Z i) = MultiTensor.Restriction A (Z j))
    {u : MultiTensor.Restriction A (Z i)} (ok : r.Active n D C P Q B h w u) :
    r.Active n D C P Q B h w (d.mp u) := by
  subst j
  exact ok


include width hx hy hz off in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem Arrays.active_ungraded :
    r.Active n D 7 Q Q (n^29) r.h (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
      (played g I pos good (padded_group res (batches bs) hl) reader) := by
  let l := batches bs
  let o := padded_group res l hl
  let L := SingleRun.right n l
  let Z := fun i => (config i
    (times (finalDots s bs V) (volume (columns (radix n) l) L)) W).tensor (K res.1)
  let x := (auxOn (radix n) l L o.q o.room o.cap).terms
  let y := SingleRun.price n l
  let z := (l.map Batch.M).prod
  have h₁ : I/x*(all l).length = I/y*(all l).length :=
    congrArg (fun a => I/a*(all l).length)
      (PackedFourier.scheduled (radix n) l L o.q o.room o.cap)
  have h₂ : I/y*(all l).length = I/y*z := congrArg (I/y*·) (PackedHistory.all_length l)
  have h₃ : I/y*z = z*(I/y) := Nat.mul_comm ..
  unfold played
  refine ungraded_copies (Z:=Z) h₃ _ (ungraded_copies (Z:=Z) h₂ _
    (ungraded_copies (Z:=Z) h₁ _ ?_))
  exact ungraded_rank b₀ res g pos hl small reader r width cost good hx hy hz off

end
end ThinMatmul.ChainRows

