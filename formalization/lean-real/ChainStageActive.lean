import ChainStageLegs
import ChainRaise

/-! Staged branch sums suffice for the complete group, with arbitrary passive
coordinates and arbitrary register placements on all boundaries. -/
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
variable {m n D I P Q t H M p s : ℕ} {hm : 0 < m}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ a.lists) (small : m ≤ 2^commonBits n)
  (reader : Group.Reader (K res.1))

/-- Widening a Fourier column stage changes neither the program's action
nor the budget charged to its graded layers. -/
theorem Columns.widen {S X J : Type} {xs : List X} {js : List J} {s : Schedule S}
    {B h c b d : ℕ} {A L M R : Dimensions} {cap : Within d M R} {side : Fin 3}
    {f : Slot → Wire M d → K hm} {z : Grid hm c b d A L M R cap side f} {cost : Limit}
    {dst : BlockAddr h xs js R d ↪ S}
    (hp : P ≤ Q) (hn : 0 < n)
    (p : Columns n D 7 P B s true cost dst z) :
    Columns n D 7 Q B s true cost dst z := by
  obtain ⟨g,act⟩ := p
  refine ⟨g.raise hn le_rfl hp le_rfl, ?_⟩
  intro a i x j data h t
  exact (congrFun (Graded.widen_run hp g.fs a) _).trans (act a i x j data h t)

variable (r : Arrays (K res.1)) (hr : r.h = reserved n D)
  (width : BodyColumns.width D ≤ Q) (cost : Limit)
  (good : SingleRun.admissible n (batches bs))
  (hx : xStages b₀ res g pos hl small reader r I cost P)
  (hy : yStages b₀ res g pos hl small reader r I Q cost)
  (hz : zStages b₀ res g pos hl small reader r I Q cost)

include hr width hx hy hz in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
theorem Arrays.active_rank (hp : Initial.width n ≤ P := by exact Nat.le_refl _) :
    let o := padded_group res (batches bs) hl
    r.Active n D 7 P Q (n^29) (padded n D)
      (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
      (g.byRank I pos (SingleRun.radix_size n).1 (SingleRun.columns_spec.mpr le_rfl) good
        (auxOn (radix n) (batches bs) (SingleRun.right n (batches bs)) o.q o.room o.cap)
        reader) := by
  intro o
  let l := batches bs
  have hb := (SingleRun.radix_size n).1
  have full := SingleRun.columns_spec.mpr (Nat.le_refl (columns (radix n) l))
  constructor
  · intro b room size p q
    let z := (BodyColumns.actual b₀ res hl small).left (BodyColumns.room res hl) o.cap
    let dst := subarray (R:=grid n l) (d:=columns (radix n) l) (tags (radix n) l) p
    have first := hx b room size dst q
    apply Realizes.relax
    refine assemble p q z (stageX res g pos reader I) _
      (BodyColumns.runX (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap z)
      (Body.outsideX (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap)
      first ?_
    apply Columns.widen hp (by have := b₀.hn; omega)
    apply matrix_columns b₀ res hl small dst hr (schedule_nd ..) (tags_nd ..) _ r.dx
    have le := GroupSize.local_le (q:=(wiresOf (radix n) l (grid n l)
        (columns (radix n) l)).length) I (V 2) (V 1) (Shape.x ∘ U)
        (wiresOf (radix n) l (grid n l) (columns (radix n) l)) le_rfl
    rw [cross_length] at le
    rw [wiresOf,cross_length] at le
    rw [cross_length]
    exact le_trans (Nat.mul_le_mul_left _ le) room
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


private theorem change_copies {A : MultiTensor.Tensor (K hm)}
    {Z : ℕ → MultiTensor.Tensor (K hm)} {r : Arrays (K hm)}
    {n D C P Q B h : ℕ} {w : Limit} {i j : ℕ}
    (e : i = j) (d : MultiTensor.Restriction A (Z i) = MultiTensor.Restriction A (Z j))
    {u : MultiTensor.Restriction A (Z i)} (ok : r.Active n D C P Q B h w u) :
    r.Active n D C P Q B h w (d.mp u) := by
  subst j
  exact ok

include hr width hx hy hz in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem Arrays.active_played (hp : Initial.width n ≤ P := by exact Nat.le_refl _) :
    r.Active n D 7 P Q (n^29) (padded n D)
      (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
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
  refine change_copies (Z:=Z) h₃ _ (change_copies (Z:=Z) h₂ _
    (change_copies (Z:=Z) h₁ _ ?_))
  exact active_rank b₀ res g pos hl small reader r hr width cost good hx hy hz hp

end
end ThinMatmul.ChainRows
