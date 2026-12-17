import ThinMatmul.AllowedPaths
import ThinMatmul.BinaryDigits
import ThinMatmul.BinaryRatios
import ThinMatmul.BoundedFirst
import ThinMatmul.ClockReplay
import ThinMatmul.CoordinateBatchHeight
import ThinMatmul.FixedConstruction
import ThinMatmul.FourierSupply
import ThinMatmul.GroupedRectNetworks
import ThinMatmul.GroupedVectorTransfer
import ThinMatmul.PackedBranchCanonical
import ThinMatmul.PackedFourierSpare
import ThinMatmul.PackedFourierXInput
import ThinMatmul.PackedRam
import ThinMatmul.PackedRamDyadic
import ThinMatmul.PathCount
import ThinMatmul.PlainPacket
import ThinMatmul.PowerIdentity
import ThinMatmul.RunClockPad
import ThinMatmul.ShortGridSquare
import ThinMatmul.SignedPanelWork
import ThinMatmul.SingleRunCap
import ThinMatmul.WeightedScanTranspose
import ThinMatmul.WindowResetResult
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
Inspect every declaration whose defining module belongs to the project.
This includes private helpers, examples, definitions and generated
declarations. The check follows dependencies outside the project too.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut declarations : Nat := 0
  let mut theoremCount : Nat := 0
  let mut modules : NameSet := {}
  for (nm, info) in env.constants do
    if let some index := env.getModuleIdxFor? nm then
      let modName := env.header.moduleNames[index.toNat]!
      if (`ThinMatmul).isPrefixOf modName then
        modules := modules.insert modName
        declarations := declarations + 1
        if info.isTheorem then theoremCount := theoremCount + 1
        for axiomName in ← Lean.collectAxioms nm do
          unless permitted.contains axiomName do
            throwError "Unexpected axiom {axiomName} in {nm} from {modName}"
  if modules.size == 0 then throwError "Missing ThinMatmul imports"
  logInfo m!"{declarations} declarations, including {theoremCount} theorem declarations, across {modules.size} modules passed the transitive axiom audit."
