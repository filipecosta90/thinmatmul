import ResidueFinishXScalar
import ResidueFinishXColumns
import GradeGridActual

/-! The grid decomposes into the ordered short-column issues followed
by one masked diagonal. Its only nonzero cleared coefficient is an
explicit product of integer quotients. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open ColumnX (Supply compileGrid padded GridAddr gridPort wires_le mask)
open Population (ell)
open PackedRestriction (Wire Dimensions wires wires_nd positions)
open PackedReserve (Within embed embed_inj wires_all)
open BodyColumns (Ready Grid hit)
open BodyColumns.Ready (Room valid)
open PackedFourier (Table)
open Initial (radius)
open Initial.Replay.GradeMeter (gridForm)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M n D N d C c b : ℕ} {hm : 0 < M} {B : Type}
    {P A L R : Dimensions} {q : Table (K hm) P d}

def subgroups (n D b : ℕ) (l : Axes hm) :=
  Initial.Replay.GradeMeter.program n D (BlockVariance.parts (D*ell n^2) l) b

def GridExact (hm : 0 < M) (n D : ℕ) (ls : List Summary) (z : ℕ) (keep : Fin N → Bool)
    (fs : StepList hm (Fin N) (Initial.width n)) :=
  ∃ head g, fs = head ++ [g] ∧ Linked hm n D ls head ∧
    ∀ i : Fin N, edges (g.cleared i) = [(i,if keep i then (z : E M) else 0)]

def costGrid (hm : 0 < M) (n D : ℕ) (vs : List Summary) :=
  (vs.map (shortBill hm n D)).sum

def maxGrid (M n D F N : ℕ) := (F + 2*(D*ell n^2))*shortLimit M n N

theorem grid_exact (s : Supply hm n P d q) (r : BodyColumns.Ready hm C c P d q)
    (room : Room A L P d) (cap : Within d P R) (hn : 513 ≤ n) (hu : D ≤ n^5)
    (small : M ≤ 2^SmoothOrders.commonBits n)
    (pos : 0 < D) (bits : SmoothOrders.commonBits n*d ≤ n^29)
    (e : B ≃ Fin b) (src dst : GridAddr B n D R d ↪ Fin N)
    (enough : b*padded n D*(wires R d).length ≤ N) :
    let ls := subgroups n D b (s.left r room).fs
    GridExact hm n D ls (product M (P 1) d) (mask cap e dst)
      (compileGrid s r room cap hn hu small pos bits e src dst enough).val.fs ∧
    costGrid hm n D ls ≤ maxGrid M n D (ColumnX.factors P d) N := by
  let a := s.left r room
  let u := ColumnX.runParts a.fs hn hu small pos a.tests a.good
  have fit : b*padded n D*ColumnX.volume a.fs ≤ N := by
    rw [a.volume_eq (wires P d) (wires_nd ..) (wires_all P d)]
    exact (Nat.mul_le_mul_left _ (wires_le cap)).trans enough
  let core := u.2.val B b N e (gridPort cap src a.source) (gridPort cap dst a.target) fit
  have p := column_run a.fs hn hu small pos a.tests a.good e
    (gridPort cap src a.source) (gridPort cap dst a.target) fit
  have le : u.1 ≤ ColumnX.factors P d + 2*(D*ell n^2) := by
    have big := Nat.mul_pos pos (Nat.pow_pos (Population.ell_pos n) (n:=2))
    have y := (Nat.le_mul_of_pos_right _ big).trans u.2.property
    exact y.trans (Nat.add_le_add_right a.len.le _)
  refine ⟨⟨core.val.fs,ColumnX.finish a.scalar (mask cap e dst),rfl,p.1,?_⟩,
    p.1.bill.trans (Nat.mul_le_mul_right _ (p.2.le.trans le))⟩
  intro i
  change [(i,(if mask cap e dst i then a.scalar else Graded.zeroCoeff hm d).cleared)] = _
  split
  · simp only [a,scalar_product]
  · rfl
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
