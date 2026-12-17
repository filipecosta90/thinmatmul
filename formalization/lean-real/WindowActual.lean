import WindowGrid
import WindowInterface
import WindowStages

set_option maxHeartbeats 650000
set_option maxRecDepth 4600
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
variable {m n D C P B H d b c I u v t : ℕ} {hm : 0 < m}
  {S X Y J : Type} {xs : List X} {ys : List Y} {js : List J} {s : Schedule S}
  {matrix : Bool} {w w' : Limit} {A L M R : Dimensions} {cap : Within d M R}
  {side : Fin 3} {f : Slot → Wire M d → K hm}

theorem load_same {z z' : Grid hm c b d A L M R cap side f}
    (e : ∀ x, z'.place x = z.place x) (data : Slot → K hm) :
    z.load data = z'.load data := by
  funext i
  simp only [Grid.using_load,e]

@[macro_inline] def runVector {z z' : Grid hm c b d A L M R cap side f}
    {dst : BlockAddr H xs js R d ↪ S} {q : Ports H ys S}
    {stage : X → J → (Y → K hm) → Slot → K hm}
    (e : ∀ x, z'.place x = z.place x)
    (p : Runs n D C P B s w dst q z stage) : RunRibbon n D C P B s false w dst q z' stage :=
  ⟨⟨p.val.fs,[]⟩,⟨p.val.depth,p.val.power,p.val.bits,by simp⟩,
    fun v a h i x j k => (p.property v a h i x j k).trans (congrFun (load_same e _) _)⟩

end ThinMatmul.ChainRows
set_option maxHeartbeats 700000
set_option maxRecDepth 4800
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open PackedRestriction (Slot Dimensions Wire Row Eval wires tags tags_nd box)
open PackedReserve (Within embed)
open PackedHistory (Batch all)
open PackedFourier (Ticket Table)
open PackedBranch (Shapes Dots Job Group batches config times volume finalDots)
open SingleRun (Three columns radix)
open SingleRun.Spare (reserved)
open SmoothOrders (Reserved needed lengthAt paddedAt commonBits)
open IntegralAlgebra.ColumnX (grid padded)
open IntegralAlgebra.BodyColumns (Grid Ready)
open Body (wiresOf staged)
open PackedDigit (cross cross_length)
open MultiState (schedule schedule_nd Shape)
variable {m n D I Q t H M p s : ℕ} {hm : 0 < m}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)


def actualDigits : Explicit.Digits res.1 (padded_group res l hl).q := by
  intro i j h
  have spec := cap_order res (t:=SingleRun.out n l i j) (by
    by_cases e : SingleRun.out n l i j = 1
    · exact .inr e
    · exact .inl (by simp [needed,e,call_length hl i h]))
  have pos : 0 < paddedAt w (SingleRun.out n l i j) := by
    obtain ⟨u,v⟩ := SingleRun.positive n l i j
    exact lt_of_lt_of_le (by unfold SingleRun.out PackedRestriction.plus;omega) spec.1
  refine ⟨SmoothOrders.shortParts res.1 pos spec.2.2,?_⟩
  simp only [padded_group,table,dite_eq_left h,digits]

def actualY (small : m ≤ 2^commonBits n) :=
  Explicit.gridY (BodyColumns.actual b₀ res hl (actual_bits b₀ small))
    (actualDigits res hl) (BodyColumns.room res hl) (padded_group res l hl).cap

theorem actualY_place (small : m ≤ 2^commonBits n) (x : Slot) :
    (actualY b₀ res hl small).place x =
      ((BodyColumns.actual b₀ res hl (actual_bits b₀ small)).right
        (BodyColumns.room res hl) (padded_group res l hl).cap).place x :=
  Explicit.gridY_place _ _ _ _ _

def actualZ (small : m ≤ 2^commonBits n) :=
  Explicit.gridZ (BodyColumns.actual b₀ res hl (actual_bits b₀ small))
    (actualDigits res hl) (BodyColumns.room res hl) (padded_group res l hl).cap

theorem actualZ_place (small : m ≤ 2^commonBits n) (x : Slot) :
    (actualZ b₀ res hl small).place x =
      ((BodyColumns.actual b₀ res hl (actual_bits b₀ small)).out
        (BodyColumns.room res hl) (padded_group res l hl).cap).place x :=
  Explicit.gridZ_place _ _ _ _ _

end ThinMatmul.ChainRows
