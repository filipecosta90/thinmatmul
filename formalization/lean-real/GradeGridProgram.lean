import GradeGridActual

/-! Use the register ordinal in the original layout. At each slot the
list agrees with the installed ribbon, including inactive coordinates. -/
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




theorem print_price [DecidableEq S] (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (columns (radix n) l) ↪ S)
    {s : Schedule S} (enough : b*padded n D*(wires (grid n l) (columns (radix n) l)).length ≤ s.size)
    (nd : s.entries.Nodup) (i : S) :
    let y := gridRun n D b (gridForm b₀ res hl small) (serial s nd i).val
    y.out.map Fraction.read = grades (printProgram b₀ res hl small e src dst enough nd).val i ∧
      y.fee ≤ gridPrice n D (ColumnX.count n (paddedAt w) l) s.size := by
  let q := (serial s nd).symm
  have ht := actual_price b₀ res hl small e (src.trans q.symm.toEmbedding)
    (dst.trans q.symm.toEmbedding) enough (serial s nd i)
  refine ⟨ht.1.trans ?_,ht.2⟩
  exact (present (placeIn q) _ i (serial s nd i) rfl).symm

theorem print_table [DecidableEq S] (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (columns (radix n) l) ↪ S)
    {s : Schedule S} (enough : b*padded n D*(wires (grid n l) (columns (radix n) l)).length ≤ s.size)
    (nd : s.entries.Nodup) :
    s.total (fun i => (gridRun n D b (gridForm b₀ res hl small) (serial s nd i).val).fee)
      ≤ s.size * gridPrice n D (ColumnX.count n (paddedAt w) l) s.size :=
  Schedule.total_le _ _ (fun i => (print_price b₀ res hl small e src dst enough nd i).2)

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
