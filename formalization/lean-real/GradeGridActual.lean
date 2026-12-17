import GradeGrid
import PrintProgram

/-! The grade generator uses the axes and the register numbers of the
actual matrix program on each chosen group of calls. -/
set_option autoImplicit false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
open Initial.Replay
open ColumnX
open ChainRows (Ribbon)
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
set_option cleanup.letToHave false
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




def gridForm (small : m ≤ 2^commonBits n) :=
  ((supply res hl).left (BodyColumns.actual b₀ res hl small) (BodyColumns.room res hl)).fs

theorem cast_value {U : Type} {p q : U → Prop} (h : p = q) (v : Subtype q) :
    (Eq.mpr (congrArg Subtype h) v).val = v.val := by subst p; rfl

theorem actual_price (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (columns (radix n) l) ↪ Fin N)
    (enough : b*padded n D*(wires (grid n l) (columns (radix n) l)).length ≤ N) (i : Fin N) :
    let y := gridRun n D b (gridForm b₀ res hl small) i.val
    y.out.map Fraction.read = grades (makeActual b₀ res hl small e src dst enough).val i ∧
      y.fee ≤ gridPrice n D (ColumnX.count n (paddedAt w) l) N := by
  have z := grid_paid (supply res hl) (BodyColumns.actual b₀ res hl small) (BodyColumns.room res hl)
    (padded_group res l hl).cap b₀.hn b₀.hu small (ColumnX.positive b₀) (bits b₀ hl) e src dst enough i
  refine ⟨?_,z.2.trans (le_of_eq (congrArg (fun t => gridPrice n D t N) (counts res hl)))⟩
  unfold makeActual
  rw [cast_value]
  · exact z.1
  · rw [← counts res hl]

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
