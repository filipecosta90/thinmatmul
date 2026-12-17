import ChainStageLegs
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


def slotEval (P : ℕ → ℕ) (x : Row) : (d : ℕ) → (∀ i, i < d → 0 < P i) → Eval P d
  | 0,_ => ()
  | u+1,h => (slotEval P x u (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      ⟨(x u).toNat % P u,Nat.mod_lt _ (h u (Nat.lt_succ_self _))⟩)

section
variable {P : Dimensions} {c b d : ℕ} {q : Table (K hm) P d}
    (r : Ready hm c b P d q) (i : Fin 3) {U : Type} (x : U → Row)
    {ok : U → Prop} (fits : ∀ z, ok z → ∀ j < d, (x z j).toNat < P i j)

theorem slotRead (k : ℕ) (h : k ≤ d) (z : U) :
    (r.readCols i x fits k h).place z =
      slotEval (P i) (x z) k (fun j hj => r.pos _ j (hj.trans_le h)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Ready.readCols,slotEval]
    exact Prod.ext (ih (by omega)) rfl

theorem slotInv (k : ℕ) (h : k ≤ d) (z : U) :
    (r.inverseCols i x fits k h).place z =
      slotEval (P i) (x z) k (fun j hj => r.pos _ j (hj.trans_le h)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Ready.inverseCols,slotEval]
    exact Prod.ext (ih (by omega)) rfl

end

def spot (u v w : Row) (d : ℕ) (P R : Dimensions)
    (pos : ∀ i j, j < d → 0 < P i j) (cap : Within d P R) : Wire R d :=
  embed cap (slotEval (P 0) u d (pos 0),slotEval (P 1) v d (pos 1),slotEval (P 2) w d (pos 2))

theorem spotY {P A L R : Dimensions} {c b d : ℕ} {q : Table (K hm) P d}
    (r : Ready hm c b P d q) (e : Ready.Room A L P d)
    (cap : Within d P R) (x : Slot) :
    spot x.2.1 x.1 x.2.2 d P R r.pos cap = (r.right e cap).place x := by
  rw [Ready.right,ColumnX.make_place]
  simp only [Ready.Y,BodyColumns.Action.adapt,BodyColumns.Action.join,id,slotRead,slotInv]
  rfl

theorem spotZ {P A L R : Dimensions} {c b d : ℕ} {q : Table (K hm) P d}
    (r : Ready hm c b P d q) (e : Ready.Room A L P d)
    (cap : Within d P R) (x : Slot) :
    spot x.2.2 x.2.1 x.1 d P R r.pos cap = (r.out e cap).place x := by
  rw [Ready.out,ColumnX.make_place]
  simp only [Ready.Z,BodyColumns.Action.adapt,BodyColumns.Action.join,id,slotRead,slotInv]
  rfl

private theorem liveOrder (_b₀ : Prepared n D M a ts F G) (res : Reserved n H (lengthAt n a.lists) p m w) (hl : l ∈ a.lists) :
    ∀ i j, j < columns (radix n) l → 0 < paddedAt w (SingleRun.out n l i j) := by
  intro i j hj
  have le := (padded_group res l hl).room i j hj
  obtain ⟨u,v⟩ := SingleRun.positive n l i j
  exact lt_of_lt_of_le (by unfold SingleRun.out PackedRestriction.plus;omega) le

def placeY (x : Slot) : Wire (grid n l) (columns (radix n) l) :=
  spot x.2.1 x.1 x.2.2 _ (fun i j => paddedAt w (SingleRun.out n l i j)) _
    (liveOrder b₀ res hl) (padded_group res l hl).cap

theorem placeY_eq (small : m ≤ 2^commonBits n) (x : Slot) :
    placeY b₀ res hl x = ((BodyColumns.actual b₀ res hl (actual_bits b₀ small)).right
      (BodyColumns.room res hl) (padded_group res l hl).cap).place x := by
  exact spotY _ _ _ _

def placeZ (x : Slot) : Wire (grid n l) (columns (radix n) l) :=
  spot x.2.2 x.2.1 x.1 _ (fun i j => paddedAt w (SingleRun.out n l i j)) _
    (liveOrder b₀ res hl) (padded_group res l hl).cap

theorem placeZ_eq (small : m ≤ 2^commonBits n) (x : Slot) :
    placeZ b₀ res hl x = ((BodyColumns.actual b₀ res hl (actual_bits b₀ small)).out
      (BodyColumns.room res hl) (padded_group res l hl).cap).place x := by
  exact spotZ _ _ _ _

end ThinMatmul.ChainRows
