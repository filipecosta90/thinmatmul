import FullSearch
import LedgerFull

/-! Charge visits to every aspect, depth and prime, separately for each
of the scales. This sum is independent of which trials pass. -/
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 1100000
namespace ThinMatmul.Cascade.Compile.Guarded.Scales
open BudgetTransfer ShortListScale
open IntegerScale (child child_eq)
variable {n t L D : ℕ} (c : Scales n t L D)

noncomputable def extra (N : ℕ) :=
  (c.top.records c.large (c.degree _ (by have := c.top.large; omega)) N).total +
  (c.mid.records c.large (c.degree _ (by have := c.mid.large; omega)) N).total +
  (c.bot.records c.large (c.degree _ (by have := c.bot.large; omega)) N).total

theorem extra_bound (L D : ℕ) :
    ∃ k : ℕ, ∀ {n t} (c : Scales n t L D) (N : ℕ), c.extra N ≤ (N+2)^k := by
  have h := Flat.volumeFee_poly (Flat.recordLimit_poly L D)
  obtain ⟨k,e⟩ := (h.add h).add h
  refine ⟨k,?_⟩
  intro n t c N
  have p := fun r (b : Flat.Paid r t L) =>
    b.records_le c.large (c.degree _ (by have := b.large;omega)) N
  exact (Nat.add_le_add (Nat.add_le_add (p n c.top) (p _ c.mid)) (p _ c.bot)).trans (e N)

end ThinMatmul.Cascade.Compile.Guarded.Scales
