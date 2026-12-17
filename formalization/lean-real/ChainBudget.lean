import ChainNearly
import ChainLoose

/-! The direct readers produce seeds with the same quantitative data
as in the stopping theorem, except for the sum of the grade parameters.
The linear allowance is used only by the sharp construction. -/
namespace ThinMatmul.BudgetTransfer
open PackedBranch (Group)
open IntegralAlgebra (K)

private theorem constants :
    ∃ L M C : ℕ, 184801 ≤ L ∧ 1001 ≤ M ∧
    2*(7*L+10267+2) ≤ C ∧ 2*(36*M+120100)+8 ≤ C/2 :=
  ⟨184801,1001,5000000,by decide,by decide,by decide,by decide⟩

theorem polynomial_readers : SparseAt (fun n C => n^C) := by
  obtain ⟨L,M,C,hL,hM,hC,cap⟩ := constants
  refine ⟨L,C,0,hL,hC,?_⟩
  intro n hn ge d hd hu z a v
  obtain ⟨b⟩ := v
  refine ⟨b,?_⟩
  intro p m w R small order
  exact ⟨Group.direct (K R.1),b.graded_readers R _ order hM cap (b.graded_ready R small hM)⟩

/-- The direct construction pays a polynomial charge for the graded
first input. This theorem alone does not give the stopping bound. -/
theorem polynomial_construction : ConstructionAt (fun n C => n^C) :=
  construction_at polynomial_readers

end ThinMatmul.BudgetTransfer
