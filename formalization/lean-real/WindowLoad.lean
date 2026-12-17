import WindowXRun
import ChainStageActive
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


def xColumns (_g : Group t s bs V U W) (hl : batches bs ∈ a.lists) (small : m ≤ 2^commonBits n) (r : Arrays (K res.1)) (I : ℕ) :=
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
    ∀ (dst : BlockAddr (r.h*u) (inputsx I V U bs n) (tags (radix n) l) (grid n l) d ↪ r.X),
      ColumnRibbon n D 7 (Initial.width n) (n^29) r.sx true (columnCost n D (paddedAt w) l) dst z

theorem xLoad {r : Arrays (K res.1)} {u : ℕ}
    (room : padded n D*u*(schedule I (V 2) (V 1) (Shape.x ∘ U)).length ≤ r.sx.size) :
    let l := batches bs
    padded n D * u * ((inputsx I V U bs n).length * ((tags (radix n) l).length *
      (wires (grid n l) (columns (radix n) l)).length)) ≤ r.sx.size := by
    intro l
    have le := GroupSize.local_le (q:=(wiresOf (radix n) l (grid n l)
        (columns (radix n) l)).length) I (V 2) (V 1) (Shape.x ∘ U)
        (wiresOf (radix n) l (grid n l) (columns (radix n) l)) le_rfl
    rw [cross_length] at le
    rw [wiresOf,cross_length] at le
    rw [inputsx,wiresOf,cross_length]
    exact le_trans (Nat.mul_le_mul_left _ le) room


def Executes.track {m h n D C P B : ℕ} {S X Y : Type} {s : Schedule S}
    {xs : List X} {ys : List Y} {p : Ports h xs S} {q : Ports h ys S}
    {hm : 0 < m} {f : Y → X → K hm} {w : Limit} {tr : Bool}
    (a : Executes n D C P B s true w p q f) :
    Executes n D C P B s tr w p q f :=
  ⟨a.1,⟨a.2.1.depth,a.2.1.power,a.2.1.bits,fun _ => a.2.1.grade rfl⟩,a.2.2⟩

end ThinMatmul.ChainRows
