import TiltMeshGridX
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxRecDepth 5400
set_option maxHeartbeats 3200000

namespace ThinMatmul.Aspect.Scale.Engine
open ChainRows
open IntegralAlgebra
open PackedRestriction (Wire wires tags box box_nd)
open PackedHistory (Batch all)
open PackedFourier (auxOn played)
open PackedBranch (Shapes Dots Job Group batches config times volume finalDots)
open SingleRun (Lists columns radix)
open Population (ell)
open SmoothOrders (Reserved needed lengthAt)
open IntegralAlgebra.ColumnX (grid)
open Body (wiresOf)
open scoped ThinMatmul.ChainRows.MoverEq
attribute [local csimp] ChainRows.Runtime.updates Recover.update
variable {m n D I Q t H p s : ℕ} {hm : 0 < m}
  {gs : Lists} {w : needed n gs → ℕ}
  (hn : 513 ≤ n) (hd : n*Population.r n*ell n ≤ D) (groups : Brief n gs)
  (res : Reserved n H (lengthAt n gs) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ gs) (small : m ≤ 2^(n^29))
  (r : Arrays (K res.1)) [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z] (track : r.track = false)
  (width : BodyColumns.width D ≤ Q)
  (fit : ∀ l ∈ bs, ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ Q ∧ 2*(j.p+1) ≤ 2^(n^29))
  (good : SingleRun.admissible n (batches bs))

def activeRank  :
    let o := padded_group res (batches bs) hl
    r.Compiled n D 7 Q Q (n^29) r.h (fee n (batches bs))
      (g.byRank I pos (SingleRun.radix_size n).1 (SingleRun.columns_spec.mpr le_rfl) good
        (auxOn (radix n) (batches bs) (SingleRun.right n (batches bs)) o.q o.room o.cap)
        (Recover.Direct.reader res.1)) := by
  intro o
  let l := batches bs
  let d := columns (radix n) l
  let L := SingleRun.right n l
  let J := I/(wiresOf (radix n) l (grid n l) d).length
  have hb := (SingleRun.radix_size n).1
  have full := SingleRun.columns_spec.mpr (Nat.le_refl (columns (radix n) l))
  let raw := Recover.Direct.group (hm:=res.1) g pos J fit
  letI := Recover.dx (hm:=res.1) (config J V U)
  letI := Recover.dy (hm:=res.1) (config J V U)
  letI := Recover.dz (hm:=res.1) (config J V U)
  constructor
  · intro b _ _ p q
    rw [track]
    let z := Explicit.gridX (actual hn hd groups res hl small) (actualDigits res hl) (columnRoom res hl) o.cap
    let dst := subarray (R:=grid n l) (d:=d) (tags (radix n) l) p
    refine assembleRibbon p q z _ _
      (BodyColumns.runX (I:=I) (L:=L) g pos hb full good (Recover.Direct.reader res.1) o.q o.room o.cap z)
      (Body.outsideX (I:=I) (L:=L) g pos hb full good (Recover.Direct.reader res.1) o.q o.room o.cap)
      (runVector (fun _ => rfl) ?_) (vectorRibbon dst z width le_rfl le_rfl)
    exact raw.1.stages hb z z.place (fun _ => rfl) full
      (box (L 2) d) (box (L 1) d) (box_nd ..) (box_nd ..)
      (fun _ h _ k => MultiTensor.mem_pair h k) le_rfl dst q
  · intro b _ _ p q
    let z := Explicit.gridY (actual hn hd groups res hl small) (actualDigits res hl) (columnRoom res hl) o.cap
    let dst := subarray (R:=grid n l) (d:=d) (tags (radix n) l) p
    refine assembleRibbon p q z _ _
      (BodyColumns.runY (I:=I) (L:=L) g pos hb full good (Recover.Direct.reader res.1) o.q o.room o.cap z)
      (Body.outsideY (I:=I) (L:=L) g pos hb full good (Recover.Direct.reader res.1) o.q o.room o.cap)
      (runVector (fun _ => rfl) ?_) (vectorRibbon dst z width le_rfl le_rfl)
    exact raw.2.1.stages hb z z.place (fun _ => rfl) full
      (box (L 0) d) (box (L 2) d) (box_nd ..) (box_nd ..)
      (fun _ h _ k => MultiTensor.mem_pair h k) le_rfl dst q
  · intro b _ _ p q
    let z := Explicit.gridZ (actual hn hd groups res hl small) (actualDigits res hl) (columnRoom res hl) o.cap
    let dst := subarray (R:=grid n l) (d:=d) (tags (radix n) l) p
    refine assembleRibbon p q z _ _
      (BodyColumns.runZ (I:=I) (L:=L) g pos hb full good (Recover.Direct.reader res.1) o.q o.room o.cap z)
      (Body.outsideZ (I:=I) (L:=L) g pos hb full good (Recover.Direct.reader res.1) o.q o.room o.cap)
      (runVector (fun _ => rfl) ?_) (vectorRibbon dst z width le_rfl le_rfl)
    exact raw.2.2.stages hb z z.place (fun _ => rfl) full
      (box (L 1) d) (box (L 0) d) (box_nd ..) (box_nd ..)
      (fun _ h _ k => MultiTensor.mem_pair h k) le_rfl dst q

end ThinMatmul.Aspect.Scale.Engine
