import TiltEntry
import TiltDirect
import TiltFirst
import TiltFactory

/-! The tilted reader gets an integer aspect, a tilt and a query.
The real exponent used to certify it never enters the generated code. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open ShortListScale SingleRun
variable {n t L q M : ℕ}

noncomputable def cost (L : ℕ) :=
  max (6*(L:ℝ)+4) (finalCost (scaleCost L) + wideAllowance (scaleCost L))

theorem ordinary (L : ℕ) : catalogCost L (scaleCost L) ≤ cost L := by
  unfold catalogCost cost
  apply max_le_max le_rfl
  apply le_add_of_nonneg_right
  unfold wideAllowance
  positivity

def Paid.lookup (h : Paid n t L) (hl : 184921 ≤ L)
    (j : Aspect n t) (hp : 1 ≤ M) (hm : M^2 ≤ n) :
    Cascade.Compile.Guarded.First.Lookup n M L (Grid.point n j.val) (cost L) := by
  intro q hq
  let p := parameters h.large hq
  let E := h.entry hl j M hm _ p.shapes.1 p.shapes.2.1
  let D := E.val
  let F := D.fundedWide E.property h.large hm p (fun i _ =>
    (D.cell i).2.wideSourceCode h.large hm hp p E.property.fits (E.property.data i))
  have lo : 0 ≤ Grid.point n j.val := by unfold Grid.point;positivity
  have hi : Grid.point n j.val ≤ 1 := by
    have hn := h.large
    unfold Grid.point
    apply (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))).mpr
    rw [one_mul]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.val.isLt)
  exact D.buildWide E.property h.large hm hp (by omega) lo hi p F
    (le_max_right ..) (le_max_left ..)

end ThinMatmul.BudgetTransfer.Flat.Tilt
