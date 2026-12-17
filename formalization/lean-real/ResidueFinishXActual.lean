import ResidueFinishXGrid

/-! Instantiate the column compiler on the actual ticket, with the
same dimensions as the grade generator. The normalization products
are bounded at every intermediate prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7700
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open PackedRestriction (wires)
open SingleRun (Three columns radix calls)
open SmoothOrders (Reserved needed lengthAt commonBits paddedAt)
open PackedHistory (Batch)
open PackedBranch (Shapes)
open PackedFourier (Ticket)
open ColumnX (GridAddr padded grid supply makeActual mask)
open Initial.Replay.GradeMeter (gridForm cast_value)
open Population (ell)
variable {m n D N b M H p : ℕ} {B : Type} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

def tickets (small : m ≤ 2^commonBits n) (b : ℕ) :=
  subgroups n D b (gridForm b₀ res hl small)

theorem actual_grid (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (SingleRun.columns (radix n) l) ↪ Fin N)
    (enough : b*padded n D*(wires (grid n l) (SingleRun.columns (radix n) l)).length ≤ N) :
    let ls := tickets b₀ res hl small b
    GridExact res.1 n D ls (product m ((padded_group res l hl).P 1) (SingleRun.columns (radix n) l))
      (mask (padded_group res l hl).cap e dst)
      (makeActual b₀ res hl small e src dst enough).val.fs ∧
    costGrid res.1 n D ls ≤ maxGrid m n D (ColumnX.count n (paddedAt w) l) N := by
  have z := grid_exact (supply res hl) (BodyColumns.actual b₀ res hl small) (BodyColumns.room res hl)
    (padded_group res l hl).cap b₀.hn b₀.hu small (ColumnX.positive b₀) (ColumnX.bits b₀ hl)
    e src dst enough
  refine ⟨?_,z.2.trans (le_of_eq (congrArg (fun t => maxGrid m n D t N) (ColumnX.counts res hl)))⟩
  unfold makeActual
  rw [cast_value]
  · exact z.1
  · rw [← ColumnX.counts res hl]

include b₀ in
theorem prefix_size (small : m ≤ 2^commonBits n) (i : ℕ) (hi : i ≤ SingleRun.columns (radix n) l) :
    product m ((padded_group res l hl).P 1) i ≤ 2^(n^29) := by
  refine (product_small ..).trans ((Nat.pow_le_pow_left small _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ hi).trans (ColumnX.bits b₀ hl))

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
