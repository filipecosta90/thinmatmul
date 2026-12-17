import WindowPlay
import PrintMatrix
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


variable (r : Arrays (K res.1)) [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z]
  (width : BodyColumns.width D ≤ Q) (cost : Limit)
  (good : SingleRun.admissible n (batches bs))
  (hx : xRuns b₀ res g pos hl small reader r I cost P)
  (hy : yRuns b₀ res g pos hl small reader r I Q cost)
  (hz : zRuns b₀ res g pos hl small reader r I Q cost)



def xProgram (hr : r.h = reserved n D) (I : ℕ) : xColumns b₀ res g hl small r I :=
  fun _ room _ dst =>
    matrix_ribbon b₀ res hl small dst hr (schedule_nd ..) (tags_nd ..)
      (xLoad res (r:=r) (bs:=bs) room) r.dx

@[macro_inline] def Arrays.windowProgram (hr : r.h = reserved n D)
    (hp : Initial.width n ≤ P)
    (hx : xRuns b₀ res g pos hl small reader r I cost P)
    (hy : yRuns b₀ res g pos hl small reader r I Q cost)
    (hz : zRuns b₀ res g pos hl small reader r I Q cost) :
    r.Compiled n D 7 P Q (n^29) (padded n D)
      (wiring+(columnCost n D (paddedAt w) (batches bs)+cost))
      (played g I pos good (padded_group res (batches bs) hl) reader) :=
  makePlayed b₀ res g pos hl small reader r width cost good hx hy hz hp
    (xProgram b₀ res g hl small r hr I)

end ThinMatmul.ChainRows

