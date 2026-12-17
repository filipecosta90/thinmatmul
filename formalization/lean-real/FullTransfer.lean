import LinearConstruction
import TiltRows
import TiltList
import CascadeThree

/-! Unconditional integral lists and three-step transfer. -/
namespace ThinMatmul.BudgetTransfer
variable {δ : ℝ} {L : ℕ}

/-- Appendix F for every tilt permitted by the integer clock. -/
theorem integral_lists (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) : AllLists δ L := by
  obtain ⟨_,_,ready⟩ := LiveChart.build (LiveChart.Front.routed LiveChart.Front.crossing) hd hh L hl
  exact all_lists_of_rows hd ((by decide : 10504 ≤ 184921).trans hl) ready

/-- Each script consists of a vector instruction and exactly three
substitutions. Running it constructs all panels and all signed gates. -/
theorem three_step_script (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    Cascade.ScriptTransfer δ L :=
  Cascade.assemble hd hl (integral_lists hd hh hl)

/-- The concrete signed integer circuit of Appendix D. -/
theorem three_step_circuit (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    Cascade.Transfer δ L :=
  (three_step_script hd hh hl).forget

end ThinMatmul.BudgetTransfer
