import ResidueFinishXMask
import GradeGridLimit

/-! Repeated use of the same batch list is paid once per occurrence
in the trace. This bounds even the policy of rebuilding every short
component after every group. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Cascade.Compile (Poly sum_bounded)
open BudgetTransfer.Flat (pageMaximum pageMaximum_poly)
open SingleRun PackedHistory
open Population (ell)
open Initial.Replay.GradeMeter (one_le)
variable {m n D M s v w : ℕ}

def allColumns (m n d N : ℕ) (f : ℕ → ℕ) (ls : Lists) :=
  (ls.map fun l => expense m n d (ColumnX.count n f l) N).sum

def perShort (v w : ℕ) :=
  3 + 6*v^31 + v^31 * pageMaximum scanPrice (v^2456) +
    pageMaximum envelope (shortInput (v^2456) v w)

def columnsMax (v w : ℕ) :=
  36*v * ((11620*(v*v^5) + 2*(v^5*v^2))*perShort v w +
    normalization (v^2456) v w (27*v^5) w)

theorem columns_poly {f g : ℕ → ℕ} (x : Poly f) (y : Poly g) :
    Poly (fun j => columnsMax (f j) (g j)) := by
  have c := Poly.constant
  have m := x.power 2456
  have d := x.power 5
  have z := x.power 31
  have inp := ((m.add z).add (c 1)).add y
  have u : Poly (fun i => perShort (f i) (g i)) :=
    (((c 3).add ((c 6).mul z)).add (z.mul (pageMaximum_poly scanPrice_poly m))).add
      (pageMaximum_poly envelope_poly inp)
  have a := (c 11620).mul (x.mul d)
  have b := (c 2).mul (d.mul (x.power 2))
  have bit := ((m.add (x.power 29)).add y).add (c 3)
  have time := (((c 27).mul d).add (y.mul (y.add (c 1)))).add (c 1)
  exact ((c 36).mul x).mul (((a.add b).mul u).add (time.mul ((c 64).mul (bit.power 2))))

theorem columns_bound (a : Three n D M) (f : ℕ → ℕ) (hn : 513 ≤ n)
    (hu : D ≤ n^5) (cost : ColumnX.total n f a.lists ≤ 11620*(n*D))
    (scale : n ≤ v) (slots : s ≤ w) (sm : m ≤ v^2456) :
    allColumns m n D s f a.lists ≤ columnsMax v w := by
  have cap := ColumnX.groups (show 257 ≤ n by omega) a
  have size := (ell_le_r n).trans ((Population.mesh_size (show 257 ≤ n by omega)).2.1.trans scale)
  have groups : a.lists.length ≤ 36*v :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Population.ell_pos n))).trans
      (cap.trans (Nat.mul_le_mul_left _ scale))
  have depth := hu.trans (Nat.pow_le_pow_left scale 5)
  have scan : scanPrice m ≤ pageMaximum scanPrice (v^2456) :=
    Finset.le_sup (f:=scanPrice) (Finset.mem_range.mpr (Nat.lt_succ_of_le sm))
  have inp : shortInput m n s ≤ shortInput (v^2456) v w := by unfold shortInput;gcongr
  have prog : envelope (shortInput m n s) ≤ pageMaximum envelope (shortInput (v^2456) v w) :=
    Finset.le_sup (f:=envelope) (Finset.mem_range.mpr (Nat.lt_succ_of_le inp))
  have paid : shortLimit m n s ≤ perShort v w := by unfold shortLimit perShort;gcongr
  unfold allColumns columnsMax
  refine (sum_bounded _ _ ?_).trans (Nat.mul_le_mul_right _ groups)
  intro l hl
  have count := (one_le n f hl).trans (cost.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul scale depth)))
  unfold expense maxGrid normalization
  gcongr

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
