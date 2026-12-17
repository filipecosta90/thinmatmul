import CompactBound
import FiniteCatalog

/-! Both register bounds hold for every modulus in a selected row of
the actual finite table, with no assumption on unused registers. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun
variable {n q C d t L D N : ℕ} {ρ : ℝ}

theorem page_short (r : CatalogRow n d C L ρ) (p : WideList.Parameters n (Φ n) q t d)
    (room : 2^(n*q) ≤ N) (sizes : r.I^t ≤ N^D ∧ r.x^t ≤ N^D ∧ r.y^t ≤ N^D)
    (j : choices n) :
    ((page r).cell j).2.u ≤ regBound C D N ∧ ((page r).cell j).2.v ≤ regBound C D N := by
  have eq : (page r).cell = fun i => ⟨IntegralPlain.chosen r.trace i,
      (Number.extract (r.data i)).compact⟩ :=
    get_record (primes n) (fun i => (⟨IntegralPlain.chosen r.trace i,
      (Number.extract (r.data i)).compact⟩ : Σ m : ℕ, Data r.I r.x r.y r.k m))
  rw [eq]
  exact Data.compact_guard _ (Number.valid _) r.fits p room sizes

theorem short_row (r : Catalog n C L ρ) (i : DepthIndex n)
    (p : WideList.Parameters n (Φ n) q t i.val.val)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (j : choices n) :
    let a := (((flatten r).row i).cell j).2
    a.u ≤ regBound C D N ∧ a.v ≤ regBound C D N := by
  have eq : (flatten r).row = fun t => page (r.row t) :=
    get_record (depths n) (fun t => page (r.row t))
  rw [eq]
  exact page_short (r.row i) p room ((page (r.row i)).base_power (page_valid _)
    r.large r.time r.reserve r.lo r.hi p deg room) j

end ThinMatmul.BudgetTransfer.Flat
