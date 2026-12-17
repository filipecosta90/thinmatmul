import RawFirstBounds
import RawFirst

/-! Structural data needed for the first leg after powering. -/
set_option autoImplicit false
namespace ThinMatmul.RawPort
open WindowPower BudgetTransfer
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {n q d t I x y k C : ℕ}

structure BaseInputs (s : StoppedCode K n q d t I x y k C) (M : ℕ) where
  up : 2 ≤ M
  large : 2304*t ≤ M
  orig : s.layout.orig.size^t ≤ M
  slots : s.layout.slots.size^t ≤ M
  length : s.fs.length ≤ M
  bands : s.bands.length ≤ M
  «prefix» : ∀ j, RawCode (Unpadded.prefixNet s.layout (s.fs.take j)) ((M+1)*128)
  key : ∀ w, Read (s.ports.key w) (wiringFee M)
  cache : s.table.cache.length ≤ M

end ThinMatmul.RawPort
