import RationalWindow
import SeedModel

/-! The local row programs are independent of the grade field. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open ReaderPolicy (WindowData)
open Layer WindowShear BlockVariance.Reader GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {A T S X Y : Type}
    {s : Schedule S} {u : Limit} {g : T → ℚ}

variable {K : Type} [Lean.Grind.CommRing K]

theorem selected_eq (h p : ℕ) (b : Bool) (l : List (Root K P)) (w : Matrices l) :
    (selected (fieldBias : Bias ℝ) h p b l w).steps =
    (selected (fieldBias : Bias ℚ) h p b l w).steps := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [selected,Full.product,ih]; rfl

theorem vary_eq (h : ℕ) (l : List (Root K P)) (w : Labels l → Matrices l) :
    Program.steps (varyBlocks (fieldBias : Bias ℝ) h l w) =
    Program.steps (varyBlocks (fieldBias : Bias ℚ) h l w) := by
  simp only [Program.steps,varyBlocks,varyRound,List.cons_append,List.nil_append,
    List.flatMap_cons,List.flatMap_nil,varyShear,selected_eq]
  rfl

theorem stage_eq (h : ℕ) (hn : 2 ≤ n) {l : List (BlockVariance.Reader K n)} (z : Stage l) :
    (Tape.ofChunk (z.compile (fieldBias : Bias ℝ) h hn)).steps =
    (Tape.ofChunk (z.compile (fieldBias : Bias ℚ) h hn)).steps := by
  rw [Tape.chunk_steps,Tape.chunk_steps]
  simp only [Stage.compile,chunk_steps,vary_eq]

end ThinMatmul.ChainRows.Prefix.Machine.Space
