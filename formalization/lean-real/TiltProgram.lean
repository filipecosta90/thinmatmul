import TiltPick
import TiltExecute
import TiltMeshRun

/-! The root may choose any admissible tilt, including zero.
The two children use ordinary readers at smaller integer scales. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

structure Stations (n u v t L : ℕ) : Prop where
  large : 184921 ≤ L
  top : Flat.Tilt.Paid n t L
  base : Flat.Paid n t L
  middle : Flat.Paid u t L
  bottom : Flat.Paid v t L

namespace Stations
variable (S : Stations n u v t L)

def firstTable (j : Flat.Aspect n t) (M : ℕ) (hm : M^2 ≤ n) :
    Lookup n M L (Grid.point n j.val) (Flat.Tilt.cost L) := by
  by_cases z : M = 0
  · subst M
    intro q hq
    let g := S.base.plainReader S.large j q hq
    exact ⟨g.F,g.valid.relax (Flat.Tilt.ordinary L),
      fun u v e => ⟨(g.batch u v e).val,((g.relax (Flat.Tilt.ordinary L)).batch u v e).property⟩⟩
  · exact S.top.lookup S.large j (Nat.pos_of_ne_zero z) hm

def execute (M : ℕ) (hm : M^2 ≤ n)
    (i : Flat.Aspect n t) (j : Flat.Aspect u t) (k : Flat.Aspect v t) : Runtime 3 :=
  outerStep i (S.firstTable i M hm) (plainStep j (S.middle.plainReader S.large j)
    (plainStep k (S.bottom.plainReader S.large k) empty))

def programs (M : ℕ) (hm : M^2 ≤ n) : List (Runtime 3) :=
  cross (Flat.aspectList n t) (cross (Flat.aspectList u t) (Flat.aspectList v t) Prod.mk)
    (fun i z => S.execute M hm i z.1 z.2)

theorem program_count (M : ℕ) (hm : M^2 ≤ n) :
    (S.programs M hm).length ≤ (n+1)*((u+1)*(v+1)) := by
  rw [programs,length_cross,length_cross]
  exact Nat.mul_le_mul (Flat.aspect_num ..) (Nat.mul_le_mul (Flat.aspect_num ..) (Flat.aspect_num ..))

end Stations
end ThinMatmul.Cascade.Compile.Guarded.First
