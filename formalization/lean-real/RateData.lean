import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The logarithmic scale and its integer ceiling. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Rate
open Real

def h (x : ℝ) := Real.logb 2 (2+x)
def ell (x : ℝ) := ⌈h x⌉₊
end ThinMatmul.Border.Rate
end
