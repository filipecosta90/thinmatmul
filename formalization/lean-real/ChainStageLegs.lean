import ChainStageActual
import ChainStageRun

/-! The remaining task on each leg after the scheduled Fourier columns
are removed. It suffices to compute the staged, masked history sums in
the interface of the actual padded grid. -/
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

def inputsx (I : ℕ) (V : Dots) (U : Shapes t) (bs : List (List Job)) (n : ℕ) :=
  schedule (I/(wiresOf (radix n) (batches bs) (grid n (batches bs))
    (columns (radix n) (batches bs))).length) (V 2) (V 1) (Shape.x ∘ U)

def stageX (I : ℕ) :=
  let l := batches bs
  let d := columns (radix n) l
  let L := SingleRun.right n l
  let J := I/(wiresOf (radix n) l (grid n l) d).length
  let ys := ((config (J*(all l).length)
      (times (finalDots s bs V) (volume d L)) W).tensor (K res.1)).xs
  fun x j => staged (radix n) 0 j ys (PackedBranch.unpack l (box (L 2) d) (box (L 1) d))
    (fun h c => ((g.read (K res.1) reader J pos).run h).maps.left c x)

def xStages (r : Arrays (K res.1)) (I : ℕ) (cost : Limit) (P : ℕ := Initial.width n) : Prop :=
  let l := batches bs
  let d := columns (radix n) l
  let L := SingleRun.right n l
  let J := I/(wiresOf (radix n) l (grid n l) d).length
  let ys := ((config (J*(all l).length)
      (times (finalDots s bs V) (volume d L)) W).tensor (K res.1)).xs
  let z := (BodyColumns.actual b₀ res hl small).left (BodyColumns.room res hl)
    (padded_group res l hl).cap
  ∀ u : ℕ, padded n D*u*(schedule I (V 2) (V 1) (Shape.x ∘ U)).length ≤ r.sx.size →
    ys.length ≤ (schedule I (V 2) (V 1) (Shape.x ∘ U)).length →
    ∀ (dst : BlockAddr (r.h*u) (inputsx I V U bs n) (tags (radix n) l) (grid n l) d ↪ r.X)
      (q : Ports (r.h*u) ys r.X),
      Stages n D 7 P (n^29) r.sx true cost dst q z (stageX res g pos reader I)

def inputsy (I : ℕ) (V : Dots) (U : Shapes t) (bs : List (List Job)) (n : ℕ) :=
  schedule (I/(wiresOf (radix n) (batches bs) (grid n (batches bs))
    (columns (radix n) (batches bs))).length) (V 0) (V 2) (Shape.y ∘ U)

def stageY (I : ℕ) :=
  let l := batches bs
  let d := columns (radix n) l
  let L := SingleRun.right n l
  let J := I/(wiresOf (radix n) l (grid n l) d).length
  let ys := ((config (J*(all l).length)
      (times (finalDots s bs V) (volume d L)) W).tensor (K res.1)).ys
  fun x j => staged (radix n) 1 j ys (PackedBranch.unpack l (box (L 0) d) (box (L 2) d))
    (fun h c => ((g.read (K res.1) reader J pos).run h).maps.right c x)

def yStages (r : Arrays (K res.1)) (I Q : ℕ) (cost : Limit) : Prop :=
  let l := batches bs
  let d := columns (radix n) l
  let L := SingleRun.right n l
  let J := I/(wiresOf (radix n) l (grid n l) d).length
  let ys := ((config (J*(all l).length)
      (times (finalDots s bs V) (volume d L)) W).tensor (K res.1)).ys
  let z := (BodyColumns.actual b₀ res hl (actual_bits b₀ small)).right (BodyColumns.room res hl)
    (padded_group res l hl).cap
  ∀ u : ℕ, r.h*u*(schedule I (V 0) (V 2) (Shape.y ∘ U)).length ≤ r.sy.size →
    ys.length ≤ (schedule I (V 0) (V 2) (Shape.y ∘ U)).length →
    ∀ (dst : BlockAddr (r.h*u) (inputsy I V U bs n) (tags (radix n) l) (grid n l) d ↪ r.Y)
      (q : Ports (r.h*u) ys r.Y),
      Stages n D 7 Q (n^29) r.sy false cost dst q z (stageY res g pos reader I)

def inputsz (I : ℕ) (V : Dots) (U : Shapes t) (bs : List (List Job)) (n : ℕ) :=
  schedule (I/(wiresOf (radix n) (batches bs) (grid n (batches bs))
    (columns (radix n) (batches bs))).length) (V 1) (V 0) (Shape.z ∘ U)

def stageZ (I : ℕ) :=
  let l := batches bs
  let d := columns (radix n) l
  let L := SingleRun.right n l
  let J := I/(wiresOf (radix n) l (grid n l) d).length
  let ys := ((config (J*(all l).length)
      (times (finalDots s bs V) (volume d L)) W).tensor (K res.1)).zs
  fun x j => staged (radix n) 2 j ys (PackedBranch.unpack l (box (L 1) d) (box (L 0) d))
    (fun h c => ((g.read (K res.1) reader J pos).run h).maps.out c x)

def zStages (r : Arrays (K res.1)) (I Q : ℕ) (cost : Limit) : Prop :=
  let l := batches bs
  let d := columns (radix n) l
  let L := SingleRun.right n l
  let J := I/(wiresOf (radix n) l (grid n l) d).length
  let ys := ((config (J*(all l).length)
      (times (finalDots s bs V) (volume d L)) W).tensor (K res.1)).zs
  let z := (BodyColumns.actual b₀ res hl (actual_bits b₀ small)).out (BodyColumns.room res hl)
    (padded_group res l hl).cap
  ∀ u : ℕ, r.h*u*(schedule I (V 1) (V 0) (Shape.z ∘ U)).length ≤ r.sz.size →
    ys.length ≤ (schedule I (V 1) (V 0) (Shape.z ∘ U)).length →
    ∀ (dst : BlockAddr (r.h*u) (inputsz I V U bs n) (tags (radix n) l) (grid n l) d ↪ r.Z)
      (q : Ports (r.h*u) ys r.Z),
      Stages n D 7 Q (n^29) r.sz false cost dst q z (stageZ res g pos reader I)


end
end ThinMatmul.ChainRows
