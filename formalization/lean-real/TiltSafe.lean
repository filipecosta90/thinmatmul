import TiltBilled
import TiltPlace

/-! Signed instructions, storage and work for every trial, before
the tests of the requested width and before minimizing the price. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L B m d r t a b K : ℕ}

namespace Stations
variable (g : Stations n u v t L)

theorem issued (i : Flat.Aspect n t) (hm : M^2 ≤ n) :
    Issued (g.firstTable i M hm) := by
  by_cases z : M = 0
  · subst M
    intro q hq u v room
    exact g.base.writes_plain g.large i q hq u v room
  · have p := g.top.visits g.large i (Nat.pos_of_ne_zero z) hm
    simp only [firstTable,dite_eq_right z]
    exact p

def Covers (L B : ℕ) :=
  ∀ n : ℕ, 0 < n → Degree n L (2+2*Flat.Tilt.cost L) (B*n)

theorem ordinary_degree (h : Covers L B) (e : 0 < n) :
    Degree n L (catalogCost L (Flat.scaleCost L)) (B*n) := by
  have s := Flat.Tilt.ordinary L
  have p : 0 ≤ catalogCost L (Flat.scaleCost L) := le_trans (by positivity) (le_max_left ..)
  exact (h n e).reduce (by linarith)

theorem secure (deg : Covers L B) (hm : M^2 ≤ n)
    (i : Flat.Aspect n t) (j : Flat.Aspect u t) (k : Flat.Aspect v t) :
    Safe B [n,u,v] (g.execute M hm i j k) := by
  have p : 0 ≤ catalogCost L (Flat.scaleCost L) := le_trans (by positivity) (le_max_left ..)
  have a : 0 < n := Nat.lt_of_lt_of_le (by decide) g.base.large
  have b : 0 < u := Nat.lt_of_lt_of_le (by decide) g.middle.large
  have c : 0 < v := Nat.lt_of_lt_of_le (by decide) g.bottom.large
  unfold execute
  rw [outer_eq,plain_eq,plain_eq]
  have s : Safe B [v] (extend (g.bottom.plainReader g.large k) empty) := Guarded.add_stage (ordinary_degree deg c) _ (within k).1 (within k).2 p
    (g.bottom.writes_plain g.large k) (initial B)
  have r : Safe B [u,v] (extend (g.middle.plainReader g.large j) (extend (g.bottom.plainReader g.large k) empty)) := Guarded.add_stage (ordinary_degree deg b) _ (within j).1 (within j).2 p
    (g.middle.writes_plain g.large j) s
  intro m N a' b' xs p' hit big ha hb eq
  exact First.add_stage a hm (deg n a) _ (within i).1 (within i).2
    (p.trans (Flat.Tilt.ordinary L)) (g.issued i hm) r hit big ha hb eq

end Stations
end ThinMatmul.Cascade.Compile.Guarded.First
