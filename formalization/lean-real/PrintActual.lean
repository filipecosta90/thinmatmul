import PrintGrid
import ColumnXProgram

/-! Instantiate the grid with the orders selected for this modulus. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
open Initial.Replay
open ChainRows (Ribbon)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option cleanup.letToHave false
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open PackedRestriction (Wire Dimensions wires wires_nd positions)
open PackedReserve (Within embed embed_inj wires_all)
open BodyColumns (Ready Grid hit)
open BodyColumns.Ready (Room valid)
open PackedFourier (Table)
variable {P A L R : Dimensions} {d C c : ℕ} {q : Table (K hm) P d}


open SmoothOrders (Reserved needed lengthAt commonBits paddedAt)
open SingleRun (Three columns radix calls)
open PackedHistory (Batch)
open PackedBranch (Shapes)
open PackedFourier (Ticket)
variable {M H p : ℕ} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

open ChainRows (Limit)
open PackedBranch (batches)


def makeActual (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (columns (radix n) l) ↪ Fin N)
    (enough : b*padded n D*(wires (grid n l) (columns (radix n) l)).length ≤ N) :
    {z : Ribbon res.1 (Fin N) (width n) // ∃ (t : ℕ) (g : Program res.1 n D N), Replays z g ∧
      Cost g (columns (radix n) l) (count n (paddedAt w) l) t ∧
      Computes (BodyColumns.actual b₀ res hl small) (BodyColumns.room res hl)
        (padded_group res l hl).cap g src dst} := by
  rw [← counts res hl]
  exact compileGrid (supply res hl) _ _ _ b₀.hn b₀.hu small (positive b₀) (bits b₀ hl) e src dst enough




end
end ThinMatmul.IntegralAlgebra.ColumnX
