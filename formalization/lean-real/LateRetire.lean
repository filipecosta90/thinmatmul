import BorderPairBudget

/-! Both factors at the end of a root have a unit coefficient. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Paired
universe u

theorem terminal_one (K : Type u) [Field K] (j : Fin 3) :
    AtOne ((physical K (repeated 1) j).prod (diag K 1)) :=
  (constant K (repeated 1) j Nat.one_pos).prod (diag_one K)

end ThinMatmul.Border.Paired
