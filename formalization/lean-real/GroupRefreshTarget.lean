import GroupRefreshFixed
import RefreshSuccess

set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Refresh

open scoped Classical in
def onTarget (z : Fin 3 → ℝ) (C : ℝ) (n : ℕ) (ts : List ℝ) (o : Fin 3) (w : Path) : ℝ :=
  if ∀ i, |rewards i ts o w - targetGain z i*n| ≤ C then 1 else 0

end ThinMatmul.Border.Refresh
