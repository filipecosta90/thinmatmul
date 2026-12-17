import ResidueFinishXActual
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

def normalization (m n N digits active : ℕ) :=
  (digits + N*(active+1) + 1) * (64*(m+n^29+N+3)^2)

def expense (m n D F N : ℕ) :=
  maxGrid m n D F N + normalization m n N (27*D) N

def openings (D b : ℕ) :=
  b*reserved n D*(wires (padded_group res l hl).P (SingleRun.columns (radix n) l)).length

def component (small : m ≤ 2^commonBits n) (b N : ℕ) :=
  costGrid res.1 n D (tickets b₀ res hl small b) +
    normalization m n N (SingleRun.columns (radix n) l) (openings res hl D b)

theorem actual_charge (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (SingleRun.columns (radix n) l) ↪ Fin N)
    (enough : b*padded n D*(wires (grid n l) (SingleRun.columns (radix n) l)).length ≤ N) :
    component b₀ res hl small b N ≤ expense m n D (ColumnX.count n (paddedAt w) l) N := by
  have count : SingleRun.columns (radix n) l ≤ 27*D := by
    have z := (ColumnX.one_group (n:=n) hl).trans (ColumnX.narrow b₀)
    omega
  have sp : reserved n D ≤ padded n D :=
    Nat.pow_le_pow_left (Nat.le_succ _) _
  have room : openings res hl D b ≤ N :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left b sp)
      (ColumnX.wires_le (padded_group res l hl).cap)).trans enough
  apply Nat.add_le_add (actual_grid b₀ res hl small e src dst enough).2
  unfold normalization
  gcongr

theorem print_charge {S : Type} [DecidableEq S] (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (SingleRun.columns (radix n) l) ↪ S)
    {s : Schedule S} (enough : b*padded n D*(wires (grid n l) (SingleRun.columns (radix n) l)).length ≤ s.size)
    (nd : s.entries.Nodup) :
    component b₀ res hl small b s.size ≤ expense m n D (ColumnX.count n (paddedAt w) l) s.size :=
  actual_charge b₀ res hl small e (src.trans (ColumnX.serial s nd).toEmbedding)
    (dst.trans (ColumnX.serial s nd).toEmbedding) enough
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
