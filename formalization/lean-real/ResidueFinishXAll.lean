import ResidueFinishXConnected
import GradeGridProgram

/-! The mask is built by probing all destinations for every active
wire. The probe budget counts the entire loop, even after a hit.
The normalization accumulator has at most n^29+1 bits, and its next
quotient is at most the common modulus. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open PackedRestriction (wires)
open SingleRun (Three radix)
open SingleRun.Spare (reserved)
open SmoothOrders (Reserved needed lengthAt commonBits paddedAt)
open PackedHistory (Batch)
open PackedBranch (Shapes)
open PackedFourier (Ticket)
open ColumnX (GridAddr padded grid supply makeActual mask)
open Initial.Replay.GradeMeter (gridForm)
open Population (ell)
variable {m n D N b M H p : ℕ} {B : Type} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

def fullComponent (small : m ≤ 2^commonBits n) (b N : ℕ) :=
  ((tickets b₀ res hl small b).map (connectedFee res.1 n D N)).sum +
    normalization m n N (SingleRun.columns (radix n) l) (openings res hl D b)

set_option linter.unusedVariables false in
theorem full_charge (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (SingleRun.columns (radix n) l) ↪ Fin N)
    (enough : b*padded n D*(wires (grid n l) (SingleRun.columns (radix n) l)).length ≤ N) :
    fullComponent b₀ res hl small b N ≤ expense m n D (ColumnX.count n (paddedAt w) l) N := by
  have count : SingleRun.columns (radix n) l ≤ 27*D := by
    have z := (ColumnX.one_group (n:=n) hl).trans (ColumnX.narrow b₀)
    omega
  have sp : reserved n D ≤ padded n D :=
    Nat.pow_le_pow_left (Nat.le_succ _) _
  have room : openings res hl D b ≤ N :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left b sp)
      (ColumnX.wires_le (padded_group res l hl).cap)).trans enough
  let u := (supply res hl).left (BodyColumns.actual b₀ res hl small) (BodyColumns.room res hl)
  have fit : b*padded n D*ColumnX.volume u.fs ≤ N := by
    rw [u.volume_eq (wires (padded_group res l hl).P (SingleRun.columns (radix n) l))
      (PackedRestriction.wires_nd ..) (PackedReserve.wires_all _ _)]
    exact (Nat.mul_le_mul_left _ (ColumnX.wires_le (padded_group res l hl).cap)).trans enough
  have c := connected_parts u.fs b₀.hn b₀.hu (ColumnX.positive b₀) u.tests u.good fit
  have r := c.trans (le_of_eq (congrArg (fun t => maxGrid m n D t N) (u.len.trans (ColumnX.counts res hl))))
  apply Nat.add_le_add r
  unfold normalization
  gcongr

theorem print_full_charge {S : Type} [DecidableEq S] (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (SingleRun.columns (radix n) l) ↪ S)
    {s : Schedule S} (enough : b*padded n D*(wires (grid n l) (SingleRun.columns (radix n) l)).length ≤ s.size)
    (nd : s.entries.Nodup) :
    fullComponent b₀ res hl small b s.size ≤ expense m n D (ColumnX.count n (paddedAt w) l) s.size :=
  full_charge b₀ res hl small e (src.trans (ColumnX.serial s nd).toEmbedding)
    (dst.trans (ColumnX.serial s nd).toEmbedding) enough
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
