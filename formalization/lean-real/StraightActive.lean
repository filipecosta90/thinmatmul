import StraightReady

namespace ThinMatmul.Aspect.Scale
open ChainRows
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Compiled depth)
open PackedRestriction (Wire wires tags box box_nd)
open PackedHistory (Batch all)
open PackedFourier (auxOn played)
open PackedBranch (Shapes Dots Job Group batches config times volume finalDots)
open SingleRun (Lists columns radix)
open Population (ell)
open SmoothOrders (Reserved needed lengthAt)
open IntegralAlgebra.ColumnX (grid)
open Body (wiresOf)
open scoped Classical
noncomputable section
variable {m n D I Q t H p s : ℕ} {hm : 0 < m}
  {gs : Lists} {w : needed n gs → ℕ}
  (hn : 513 ≤ n) (hd : n*Population.r n*ell n ≤ D) (groups : Brief n gs)
  (res : Reserved n H (lengthAt n gs) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ gs) (small : m ≤ 2^(n^29))
  (r : Arrays (K res.1)) (track : r.track = false)
  (width : BodyColumns.width D ≤ Q)
  (fit : ∀ l ∈ bs, ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ Q ∧ 2*(j.p+1) ≤ 2^(n^29))
  (good : SingleRun.admissible n (batches bs))

def gridFee (n : ℕ) (l : List Batch) : Limit :=
  ⟨3*columns (radix n) l,0,columns (radix n) l⟩

def readFee (l : List Batch) : Limit := ⟨1+depth l,0,0⟩

def fee (n : ℕ) (l : List Batch) := wiring+(gridFee n l+readFee l)

include hn hd groups small track width fit in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem active_rank :
    let o := padded_group res (batches bs) hl
    r.Active n D 7 Q Q (n^29) r.h (fee n (batches bs))
      (g.byRank I pos (SingleRun.radix_size n).1 (SingleRun.columns_spec.mpr le_rfl) good
        (auxOn (radix n) (batches bs) (SingleRun.right n (batches bs)) o.q o.room o.cap)
        (Group.direct (K res.1))) := by
  intro o
  let l := batches bs
  let d := columns (radix n) l
  let L := SingleRun.right n l
  let J := I/(wiresOf (radix n) l (grid n l) d).length
  let reader := Group.direct (K res.1)
  have hb := (SingleRun.radix_size n).1
  have full := SingleRun.columns_spec.mpr (Nat.le_refl (columns (radix n) l))
  have raw := Compiled.byResidue (hm:=res.1) g fit J pos
  constructor
  · intro b _ _ p q
    rw [track]
    let z := (actual hn hd groups res hl small).left (columnRoom res hl) o.cap
    let dst := subarray (R:=grid n l) (d:=d) (tags (radix n) l) p
    refine assemble p q z _ _
      (BodyColumns.runX (I:=I) (L:=L) g pos hb full good reader o.q o.room o.cap z)
      (Body.outsideX (I:=I) (L:=L) g pos hb full good reader o.q o.room o.cap)
      ?_ (vector_columns dst z width le_rfl le_rfl)
    exact raw.1.stages hb z
      (box (L 2) d) (box (L 1) d) (box_nd ..) (box_nd ..) le_rfl dst q
  · intro b _ _ p q
    let z := (actual hn hd groups res hl small).right (columnRoom res hl) o.cap
    let dst := subarray (R:=grid n l) (d:=d) (tags (radix n) l) p
    refine assemble p q z _ _
      (BodyColumns.runY (I:=I) (L:=L) g pos hb full good reader o.q o.room o.cap z)
      (Body.outsideY (I:=I) (L:=L) g pos hb full good reader o.q o.room o.cap)
      ?_ (vector_columns dst z width le_rfl le_rfl)
    exact raw.2.1.stages hb z
      (box (L 0) d) (box (L 2) d) (box_nd ..) (box_nd ..) le_rfl dst q
  · intro b _ _ p q
    let z := (actual hn hd groups res hl small).out (columnRoom res hl) o.cap
    let dst := subarray (R:=grid n l) (d:=d) (tags (radix n) l) p
    refine assemble p q z _ _
      (BodyColumns.runZ (I:=I) (L:=L) g pos hb full good reader o.q o.room o.cap z)
      (Body.outsideZ (I:=I) (L:=L) g pos hb full good reader o.q o.room o.cap)
      ?_ (vector_columns dst z width le_rfl le_rfl)
    exact raw.2.2.stages hb z
      (box (L 1) d) (box (L 0) d) (box_nd ..) (box_nd ..) le_rfl dst q

private theorem change_copies {A : MultiTensor.Tensor (K hm)}
    {Z : ℕ → MultiTensor.Tensor (K hm)} {r : Arrays (K hm)}
    {n D C P Q B h : ℕ} {w : Limit} {i j : ℕ}
    (e : i = j) (d : MultiTensor.Restriction A (Z i) = MultiTensor.Restriction A (Z j))
    {u : MultiTensor.Restriction A (Z i)} (ok : r.Active n D C P Q B h w u) :
    r.Active n D C P Q B h w (d.mp u) := by
  subst j
  exact ok

include hn hd groups small track width fit in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem active_played :
    r.Active n D 7 Q Q (n^29) r.h (fee n (batches bs))
      (played g I pos good (padded_group res (batches bs) hl) (Group.direct (K res.1))) := by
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
  exact active_rank hn hd groups res g pos hl small r track width fit good

end
end ThinMatmul.Aspect.Scale
