import TiltDirectBase
import FiniteBook

/-! A full page stores its dimensions and a finite payload for each
prime. Its tilt is the integer parameter of the trace. -/
set_option autoImplicit false

namespace ThinMatmul.BudgetTransfer.Flat.Entry
open SingleRun IntegralPlain RunLoans
variable {n : ℕ} (D : Entry n)

structure WideValid (d C L M : ℕ) (ρ : ℝ) : Prop where
  fits : Fits D.I D.x D.y D.k
  data : ∀ j, (D.cell j).2.WideValid n d C M
  origin : ∃ a : Three n d M, DimensionsAt ρ L a ∧ D.I = actualCopies L a ∧
    D.x = final L a 1 ∧ D.y = final L a 2 ∧ D.k = final L a 0 ∧
    D.modulus = chosen a

end ThinMatmul.BudgetTransfer.Flat.Entry
