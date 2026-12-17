import GuardedPageReady
import PowerPass

/-! A varying-gap search with a single polynomial bound on the
specified charges. Each scan includes the input and output indices.
The separate materialization pass produces the prime-local records. -/
namespace ThinMatmul.Cascade.Compile.Guarded
open Filter ShortListScale BudgetTransfer
variable {L F : ℕ} {δ : ℝ}

def totalCharge (M : Machine) (guard : Allows M.L M.J F) (a b K W R : ℕ) :=
  (paid M a b K W R).2 + measuredWork M.table a b + computations M guard (a*b)

theorem degree (L C F : ℕ) : ∃ k : ℕ, ∀ M : Machine, M.L = L → M.J = C →
    ∀ (guard : Allows M.L M.J F) (a b K W R : ℕ), 0 < a → 0 < b → Fits M (a*b) →
      totalCharge M guard a b K W R ≤ (a*b+2)^k := by
  obtain ⟨s,x⟩ := uniform
  obtain ⟨u,y⟩ := uniform_area L C
  obtain ⟨v,z⟩ := full_computations C L F
  have h := Poly.linear.add (Poly.constant 2)
  obtain ⟨k,bound⟩ := ((h.power s).add (h.power u)).add (h.power v)
  refine ⟨k,?_⟩
  intro M l j guard a b K W R ha hb fit
  exact (Nat.add_le_add (Nat.add_le_add (x M a b K W R fit).2
    (y M a b l j ha hb fit.1 fit.2.1 fit.2.2)) (z M l j guard _ fit)).trans (bound (a*b))

def Covered (M : Machine) (guard : Allows M.L M.J F) (k : ℕ) (ρ x H S E : ℝ) : Prop :=
  ∀ K W R : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-E) → vol x*H ≤ W → vol x*(1+H*S) ≤ R →
    let a := rows ρ x
    let b := cols ρ x
    ∃ p, (share M (a*b)).run a b K W R = some p ∧
      (paid M a b K W R).1 = some p ∧ totalCharge M guard a b K W R ≤ (a*b+2)^k

end ThinMatmul.Cascade.Compile.Guarded
