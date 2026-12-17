import ChainStageLegs
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralLayers (raw)
open PackedRestriction (Slot Dimensions Wire wires)
open PackedReserve (Within embed wires_all)
open MultiTensor (mem_pair)
open MultiState (Coord schedule)
open PackedBranch (allocate allocate_mem label_eq)
open PackedDigit (cross)
open Panel (total total_congr)
open IntegralAlgebra.BodyColumns (Grid)
open scoped Classical
noncomputable section
variable {m n D C P B H d b c I u v t : ℕ} {hm : 0 < m}
  {S X Y J : Type} {xs : List X} {ys : List Y} {js : List J} {s : Schedule S}
  {matrix : Bool} {w w' : Limit} {A L M R : Dimensions} {cap : Within d M R}
  {side : Fin 3} {f : Slot → Wire M d → K hm}

def Runs (n D C P B : ℕ) (s : Schedule S) (w : Limit)
    (dst : BlockAddr H xs js R d ↪ S) (q : Ports H ys S)
    (grid : Grid hm c b d A L M R cap side f)
    (stage : X → J → (Y → K hm) → Slot → K hm) :=
  {code : Program hm n D C P B s false w //
    ∀ (v : S → K hm) (a : Fin H → Y → K hm),
      (∀ i y hy, v (atPort q i y hy) = a i y) →
      ∀ i x j z, Layer.run (raw code.fs) v (dst (i,x,j,z)) =
        grid.load (stage x.1 j.1 (a i)) z}
end
end ThinMatmul.ChainRows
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

def yRuns (r : Arrays (K res.1)) (I Q : ℕ) (cost : Limit) :=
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
      Runs n D 7 Q (n^29) r.sy cost dst q z (stageY res g pos reader I)

def zRuns (r : Arrays (K res.1)) (I Q : ℕ) (cost : Limit) :=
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
      Runs n D 7 Q (n^29) r.sz cost dst q z (stageZ res g pos reader I)


end
end ThinMatmul.ChainRows

