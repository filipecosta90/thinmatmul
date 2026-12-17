import ResidueFinishXBoundary
import ResidueFinishXTabPrice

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

def publicBoundary (s : Supply hm n P d q) (r : BodyColumns.Ready hm C c P d q)
    (cap : Within d P R) (e : B ≃ Fin b) (port : GridAddr B n D R d ↪ Fin N)
    (pre : Bool) :=
  if b = 0 then [] else boundary s r cap e port pre

theorem publicBoundary_eq (s : Supply hm n P d q) (r : BodyColumns.Ready hm C c P d q)
    (cap : Within d P R) (e : B ≃ Fin b) (port : GridAddr B n D R d ↪ Fin N)
    (pre : Bool) :
    publicBoundary s r cap e port pre = boundary s r cap e port pre := by
  unfold publicBoundary
  split
  · subst b; rfl
  · rfl

def Finished (hm : 0 < M) (n D : ℕ) (ls : List Summary) (links : List (Cables N)) (z : ℕ) (keep : Fin N → Bool)
    (fs : StepList hm (Fin N) (Initial.width n)) :=
  ∃ head g, fs = head ++ [g] ∧ Correspond hm n D ls links head ∧
    ∀ i : Fin N, edges (g.cleared i) = [(i,if keep i then (z : E M) else 0)]

theorem grid_build (s : Supply hm n P d q) (r : BodyColumns.Ready hm C c P d q)
    (room : Room A L P d) (cap : Within d P R) (hn : 513 ≤ n) (hu : D ≤ n^5)
    (small : M ≤ 2^SmoothOrders.commonBits n)
    (pos : 0 < D) (bits : SmoothOrders.commonBits n*d ≤ n^29)
    (e : B ≃ Fin b) (src dst : GridAddr B n D R d ↪ Fin N)
    (enough : b*padded n D*(wires R d).length ≤ N) :
    let ls := subgroups n D b (s.left r room).fs
    let ds := (BlockVariance.parts (D*ell n^2) (s.left r room).fs).map Initial.Replay.GradeMeter.dims
    Finished hm n D ls (draw n D N ds b (publicBoundary s r cap e src true) (publicBoundary s r cap e dst false)) (product M (P 1) d) (mask cap e dst)
      (compileGrid s r room cap hn hu small pos bits e src dst enough).val.fs := by
  let a := s.left r room
  let u := ColumnX.runParts a.fs hn hu small pos a.tests a.good
  have fit : b*padded n D*ColumnX.volume a.fs ≤ N := by
    rw [a.volume_eq (wires P d) (wires_nd ..) (wires_all P d)]
    exact (Nat.mul_le_mul_left _ (wires_le cap)).trans enough
  let core := u.2.val B b N e (gridPort cap src a.source) (gridPort cap dst a.target) fit
  have p := plotted_run a.fs hn hu small pos a.tests a.good e
    (gridPort cap src a.source) (gridPort cap dst a.target) fit
  refine ⟨core.val.fs,ColumnX.finish a.scalar (mask cap e dst),rfl,?_,?_⟩
  · rw [publicBoundary_eq,publicBoundary_eq,boundary_eq s r room,boundary_eq s r room]
    exact p
  intro i
  change [(i,(if mask cap e dst i then a.scalar else Graded.zeroCoeff hm d).cleared)] = _
  split
  · simp only [a,scalar_product]
  · rfl
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
