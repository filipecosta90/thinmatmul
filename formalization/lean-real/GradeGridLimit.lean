import GradeGridProgram
import ColumnXBill
import LedgerRoots

/-! Count every occurrence in the trace. The bound on the aggregate
number of factors applies separately to each group, even if the same
batch list occurs many times. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6600
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open Cascade.Compile (Poly sum_bounded)
open SingleRun PackedHistory
open Population (ell)
variable {n D M s v w : ℕ}

def columnWork (n d size : ℕ) (f : ℕ → ℕ) (ls : Lists) :=
  (ls.map fun l => size * gridPrice n d (ColumnX.count n f l) size).sum

theorem one_le (n : ℕ) (f : ℕ → ℕ) {l : List Batch} {ls : Lists} (mem : l ∈ ls) :
    ColumnX.count n f l ≤ ColumnX.total n f ls := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    rw [ColumnX.total_cons]
    rcases List.mem_cons.mp mem with rfl|tail
    · exact Nat.le_add_right _ _
    · exact (ih tail).trans (Nat.le_add_left _ _)

def columnMax (v w : ℕ) :=
  36*v * (w * ((11620*(v*v^5) + 2*(v^5*v^2))*price v w + 1))

theorem column_poly {f g : ℕ → ℕ} (x : Poly f) (y : Poly g) :
    Poly (fun j => columnMax (f j) (g j)) := by
  have a := (Poly.constant 11620).mul (x.mul (x.power 5))
  have b := (Poly.constant 2).mul ((x.power 5).mul (x.power 2))
  exact ((Poly.constant 36).mul x).mul
    (y.mul (((a.add b).mul (price_poly x y)).add (Poly.constant 1)))

theorem column_bound (a : Three n D M) (f : ℕ → ℕ) (hn : 513 ≤ n)
    (hu : D ≤ n^5) (cost : ColumnX.total n f a.lists ≤ 11620*(n*D))
    (scale : n ≤ v) (slots : s ≤ w) :
    columnWork n D s f a.lists ≤ columnMax v w := by
  have cap := ColumnX.groups (show 257 ≤ n by omega) a
  have bits := (Nat.log2_le_self s).trans slots
  have size := (ell_le_r n).trans ((Population.mesh_size (show 257 ≤ n by omega)).2.1.trans scale)
  have time : price n s.log2 ≤ price v w := by
    unfold price pay atom
    dsimp only
    gcongr
  have groups : a.lists.length ≤ 36*v :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Population.ell_pos n))).trans
      (cap.trans (Nat.mul_le_mul_left _ scale))
  have depth := hu.trans (Nat.pow_le_pow_left scale 5)
  unfold columnWork columnMax
  refine (sum_bounded _ _ ?_).trans (Nat.mul_le_mul_right _ groups)
  intro l hl
  have count := (one_le n f hl).trans (cost.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul scale depth)))
  unfold gridPrice
  gcongr

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
