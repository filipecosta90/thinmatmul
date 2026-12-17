import WindowPlace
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

theorem spotX {P A L R : Dimensions} {c b d : ℕ} {q : Table (K hm) P d}
    (r : Ready hm c b P d q) (e : Ready.Room A L P d)
    (cap : Within d P R) (x : Slot) :
    spot x.1 x.2.2 x.2.1 d P R r.pos cap = (r.left e cap).place x := by
  rw [Ready.left,ColumnX.make_place]
  simp only [Ready.X,BodyColumns.Action.adapt,BodyColumns.Action.join,id,slotRead,slotInv]
  rfl
private theorem capX (_b₀ : Prepared n D M a ts F G) (res : Reserved n H (lengthAt n a.lists) p m w) (hl : l ∈ a.lists) :
    ∀ i j, j < columns (radix n) l → 0 < paddedAt w (SingleRun.out n l i j) := by
  intro i j hj
  have le := (padded_group res l hl).room i j hj
  obtain ⟨u,v⟩ := SingleRun.positive n l i j
  exact lt_of_lt_of_le (by unfold SingleRun.out PackedRestriction.plus;omega) le

def placeX (x : Slot) : Wire (grid n l) (columns (radix n) l) :=
  spot x.1 x.2.2 x.2.1 _ (fun i j => paddedAt w (SingleRun.out n l i j)) _
    (capX b₀ res hl) (padded_group res l hl).cap

theorem placeX_eq (small : m ≤ 2^commonBits n) (x : Slot) :
    placeX b₀ res hl x = ((BodyColumns.actual b₀ res hl small).left
      (BodyColumns.room res hl) (padded_group res l hl).cap).place x := by
  exact spotX _ _ _ _


end ThinMatmul.ChainRows
