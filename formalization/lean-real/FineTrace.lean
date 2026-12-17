import StripAPI

/-! The logarithmic sizes recorded for an initial panel. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border.Fine
open Real

abbrev lg (n : ℕ) := Real.logb 2 n
abbrev pow (x : ℝ) := (2:ℝ)^x

structure Seed (V : Box) (ρ y E c : ℝ) : Prop where
  pos : ∀ i, 0 < V i
  size : ∀ i, c*y ≤ lg (V i) ∧ lg (V i) ≤ 4*y
  left : 2*(1-ρ)*y ≤ lg (V 1)
  right : 2*ρ*y ≤ lg (V 2)
  cap : lg (V 2) ≤ 2*ρ*y+1/2
  width : 2*ρ*(1-ρ)*y-E ≤ lg (V 0)

end ThinMatmul.Border.Fine
