import BorderColumnsCeil
import ChainBudget
import ColumnRange
import FieldProgram
import FixedGapField
import FixedGapRing
import FixedGapSigned
import FixedResult
import GapCutoff
import GapRectangular
import GrowBelow
import GrowResult
import InputOptimal
import IntegerKernelFile
import IntegerScaleFinal
import MeshLayoutPaid
import MeshReplayCost
import MeshScanSchedule
import OneGridFinal
import OrderCommon
import OrderScale
import PairJoint
import PointInterpolation
import RamWireFreezeBanks
import RamWireFreezeIngress
import RamWireReplay
import RankDelivery
import ReadersComplete
import RealBalance
import ResidueFinishXActualWires
import ResidueLayoutSpace
import ScanGeneral
import Scans
import StraightExamples
import Theorem11
import TiltResult
import TransferComplete
import UniformField
import UniformRing
import UniformSigned
import ThinMatmul.BinaryDigits
import ThinMatmul.BinaryRatios
import ThinMatmul.GroupedRectNetworks

/-! Public entry points and the rounded width used in the abstract. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Grow
open Real Filter
universe u

theorem border_floor_bound :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ β : ℝ, 0≤β → β≤1/2 →
      ∀ (K : Type u) [Field K], ∃ r : ℕ,
        Ranked r (multiplication K N N ⌊(N:ℝ)^β⌋₊) ∧
        (r:ℝ) ≤ (2+C*Rate.h (logb 2 N)^3/√(logb 2 N))*(N:ℝ)^2 := by
  obtain ⟨C,pos,all⟩ := border_square
  refine ⟨C,pos,?_⟩
  intro N hn β _ hu
  have one : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  apply all N hn
  rw [Real.sqrt_eq_rpow]
  exact (Nat.cast_le (α:=ℝ)).mp (((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^β)).trans
    (rpow_le_rpow_of_exponent_le one hu)).trans (Nat.le_ceil _))

end ThinMatmul.Border.Grow
end
