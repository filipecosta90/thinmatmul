import WindowInterface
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

def xRuns (r : Arrays (K res.1)) (I : ℕ) (cost : Limit) (P : ℕ := Initial.width n) :=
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
      RunRibbon n D 7 P (n^29) r.sx true cost dst q z (stageX res g pos reader I)


end
end ThinMatmul.ChainRows
