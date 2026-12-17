import ChainStageLegs

/-! The same packed orders can be executed without the grade requirement
on the first leg. These columns use one step per full order. -/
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


def plainStages (r : Arrays (K res.1)) (I Q : ℕ) (cost : Limit) : Prop :=
  let l := batches bs
  let d := columns (radix n) l
  let L := SingleRun.right n l
  let J := I/(wiresOf (radix n) l (grid n l) d).length
  let ys := ((config (J*(all l).length)
      (times (finalDots s bs V) (volume d L)) W).tensor (K res.1)).xs
  let z := (BodyColumns.actual b₀ res hl (actual_bits b₀ small)).left (BodyColumns.room res hl)
    (padded_group res l hl).cap
  ∀ u : ℕ, r.h*u*(schedule I (V 2) (V 1) (Shape.x ∘ U)).length ≤ r.sx.size →
    ys.length ≤ (schedule I (V 2) (V 1) (Shape.x ∘ U)).length →
    ∀ (dst : BlockAddr (r.h*u) (inputsx I V U bs n) (tags (radix n) l) (grid n l) d ↪ r.X)
      (q : Ports (r.h*u) ys r.X),
      Stages n D 7 Q (n^29) r.sx false cost dst q z (stageX res g pos reader I)

def Arrays.PlainX {A T : MultiTensor.Tensor (K hm)} (r : Arrays (K hm)) (n D Q : ℕ)
    (w : Limit) (f : MultiTensor.Restriction A T) : Prop :=
  ∀ u : ℕ, r.h*u*A.xs.length ≤ r.sx.size → T.xs.length ≤ A.xs.length →
    ∀ (p : Ports (r.h*u) A.xs r.X) (q : Ports (r.h*u) T.xs r.X),
      Realizes n D 7 Q (n^29) r.sx false w p q f.maps.left

variable (r : Arrays (K res.1)) (width : BodyColumns.width D ≤ Q) (cost : Limit)
  (good : SingleRun.admissible n (batches bs))
  (hx : plainStages b₀ res g pos hl small reader r I Q cost)

include width hx in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem Arrays.plain_rank :
    let o := padded_group res (batches bs) hl
    r.PlainX n D Q (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
      (g.byRank I pos (SingleRun.radix_size n).1 (SingleRun.columns_spec.mpr le_rfl) good
        (auxOn (radix n) (batches bs) (SingleRun.right n (batches bs)) o.q o.room o.cap)
        reader) := by
  intro o b room size p q
  let l := batches bs
  have hb := (SingleRun.radix_size n).1
  have full := SingleRun.columns_spec.mpr (Nat.le_refl (columns (radix n) l))
  let z := (BodyColumns.actual b₀ res hl (actual_bits b₀ small)).left (BodyColumns.room res hl) o.cap
  let dst := subarray (R:=grid n l) (d:=columns (radix n) l) (tags (radix n) l) p
  have first := hx b room size dst q
  refine assemble p q z (stageX res g pos reader I) _
    (BodyColumns.runX (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap z)
    (Body.outsideX (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap)
    first ?_
  exact vector_actual (paddedAt w) dst z width

private theorem plain_copies {A : MultiTensor.Tensor (K hm)}
    {Z : ℕ → MultiTensor.Tensor (K hm)} {r : Arrays (K hm)}
    {n D Q : ℕ} {w : Limit} {i j : ℕ}
    (e : i = j) (d : MultiTensor.Restriction A (Z i) = MultiTensor.Restriction A (Z j))
    {u : MultiTensor.Restriction A (Z i)} (ok : r.PlainX n D Q w u) :
    r.PlainX n D Q w (d.mp u) := by
  subst j
  exact ok

include width hx in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem Arrays.plain_played :
    r.PlainX n D Q (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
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
  refine plain_copies (Z:=Z) h₃ _ (plain_copies (Z:=Z) h₂ _
    (plain_copies (Z:=Z) h₁ _ ?_))
  exact plain_rank b₀ res g pos hl small reader r width cost good hx

end
end ThinMatmul.ChainRows

