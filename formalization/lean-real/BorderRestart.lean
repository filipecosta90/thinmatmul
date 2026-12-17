import BorderModel
import BorderRoute

/-! The residual diagonal tensor has a single coefficient equal to one. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border
universe u

theorem diag_one (K : Type u) [Field K] : AtOne (diag K 1) :=
  ⟨0,0,0,by simp⟩

end ThinMatmul.Border
