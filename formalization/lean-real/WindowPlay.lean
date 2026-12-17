import WindowLoad
import WindowActual
import WindowColumns
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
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
variable {m n D I P Q t H M p s : ℕ} {hm : 0 < m}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ a.lists) (small : m ≤ 2^commonBits n)
  (reader : Group.Reader (K res.1))

variable (r : Arrays (K res.1)) [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z]
  (width : BodyColumns.width D ≤ Q) (cost : Limit)
  (good : SingleRun.admissible n (batches bs))
  (hx : xRuns b₀ res g pos hl small reader r I cost P)
  (hy : yRuns b₀ res g pos hl small reader r I Q cost)
  (hz : zRuns b₀ res g pos hl small reader r I Q cost)

@[macro_inline] private def track {m h n D C P B : ℕ} {S X Y : Type} {s : Schedule S}
    {xs : List X} {ys : List Y} {p : Ports h xs S} {q : Ports h ys S}
    {hm : 0 < m} {f : Y → X → K hm} {w : Limit} {tr : Bool}
    (a : Executes n D C P B s true w p q f) :
    Executes n D C P B s tr w p q f :=
  ⟨a.1,⟨a.2.1.depth,a.2.1.power,a.2.1.bits,fun _ => a.2.1.grade rfl⟩,a.2.2⟩


set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
@[macro_inline] def Arrays.makeRank (hp : Initial.width n ≤ P) (cols : xColumns b₀ res g hl small r I) :
    let o := padded_group res (batches bs) hl
    r.Compiled n D 7 P Q (n^29) (padded n D)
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
    let dst := subarray (R:=grid n l) (d:=columns (radix n) l) (tags (radix n) l) p
    let first := hx b room size dst q
    apply ThinMatmul.ChainRows.track
    refine assembleRibbon p q ((BodyColumns.actual b₀ res hl small).left (BodyColumns.room res hl) o.cap) (stageX res g pos reader I) _
      (BodyColumns.runX (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap _)
      (Body.outsideX (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap)
      first ?_
    exact largerColumn hp (cols b room size dst)
  · intro b room size p q
    let z := actualY b₀ res hl small
    let dst := subarray (R:=grid n l) (d:=columns (radix n) l) (tags (radix n) l) p
    let first := hy b room size dst q
    refine assembleRibbon p q z (stageY res g pos reader I) _
      (BodyColumns.runY (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap z)
      (Body.outsideY (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap)
      (runVector (actualY_place b₀ res hl small) first) ?_
    exact vectorRibbon dst z width (Nat.le_add_left ..) ((Nat.le_add_left _ _).trans (Nat.le_add_right ..))
  · intro b room size p q
    let z := actualZ b₀ res hl small
    let dst := subarray (R:=grid n l) (d:=columns (radix n) l) (tags (radix n) l) p
    let first := hz b room size dst q
    refine assembleRibbon p q z (stageZ res g pos reader I) _
      (BodyColumns.runZ (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap z)
      (Body.outsideZ (I:=I) (L:=SingleRun.right n l) g pos hb full good reader o.q o.room o.cap)
      (runVector (actualZ_place b₀ res hl small) first) ?_
    exact vectorRibbon dst z width (Nat.le_add_left ..) ((Nat.le_add_left _ _).trans (Nat.le_add_right ..))


private theorem change_copies {A : MultiTensor.Tensor (K hm)}
    {Z : ℕ → MultiTensor.Tensor (K hm)} {r : Arrays (K hm)}
    {n D C P Q B h : ℕ} {w : Limit} {i j : ℕ}
    (e : i = j) (d : MultiTensor.Restriction A (Z i) = MultiTensor.Restriction A (Z j))
    (u : MultiTensor.Restriction A (Z i)) :
    r.Compiled n D C P Q B h w u =
    r.Compiled n D C P Q B h w (d.mp u) := by
  subst j
  rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
@[macro_inline] def Arrays.makePlayed (hp : Initial.width n ≤ P) (cols : xColumns b₀ res g hl small r I) :
    r.Compiled n D 7 P Q (n^29) (padded n D)
      (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
      (played g I pos good (padded_group res (batches bs) hl) reader) := by
  have castType : (r.Compiled n D 7 P Q (n^29) (padded n D)
      (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
      (g.byRank I pos (SingleRun.radix_size n).1 (SingleRun.columns_spec.mpr le_rfl) good
        (auxOn (radix n) (batches bs) (SingleRun.right n (batches bs))
          (padded_group res (batches bs) hl).q (padded_group res (batches bs) hl).room
          (padded_group res (batches bs) hl).cap) reader)) =
    r.Compiled n D 7 P Q (n^29) (padded n D)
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
    have f : (r.Compiled n D 7 P Q (n^29) (padded n D)
        (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
        (g.byRank I pos (SingleRun.radix_size n).1 (SingleRun.columns_spec.mpr le_rfl) good
          (auxOn (radix n) l L o.q o.room o.cap) reader)) =
      r.Compiled n D 7 P Q (n^29) (padded n D)
        (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
        (played g I pos good o reader) := by
      unfold played
      refine Eq.trans ?_ (change_copies (Z:=Z) h₃ _ _)
      refine Eq.trans ?_ (change_copies (Z:=Z) h₂ _ _)
      exact change_copies (Z:=Z) h₁ _ _
    exact f
  apply castType.mp
  exact makeRank b₀ res g pos hl small reader r width cost good hx hy hz hp cols

end ThinMatmul.ChainRows

