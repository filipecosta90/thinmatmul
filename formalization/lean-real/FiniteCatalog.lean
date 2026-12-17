import CompactSeed
import FiniteBook
import FiniteExtract

/-! A finite input for all powers. No row of this table contains a program
indexed by tensor length, a real scalar, a type, or an opaque slot function. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain RunLoans
variable {n d C L : ℕ} {ρ : ℝ}

def depths (n : ℕ) : Schedule (DepthIndex n) where
  entries := (List.finRange (n^5+1)).filterMap fun i =>
    if h : n*BlockVariance.sigma n ≤ i.val then some (⟨i,h⟩ : DepthIndex n) else none
  covers i := by
    refine List.mem_filterMap.mpr ⟨i.val,List.mem_finRange _,?_⟩
    rw [dite_eq_left (show n*BlockVariance.sigma n ≤ i.val.val from i.property)]

def page (D : CatalogRow n d C L ρ) : Entry n :=
  ⟨D.I,D.x,D.y,D.k,record (primes n) (fun j => ⟨chosen D.trace j,(Number.extract (D.data j)).compact⟩)⟩

theorem page_valid (D : CatalogRow n d C L ρ) : (page D).Valid d C L ρ := by
  refine ⟨D.fits,?_,D.trace,D.dims,D.count,D.rows,D.cols,D.width,?_⟩
  · intro j
    have eq : (page D).cell = fun t => ⟨chosen D.trace t, (Number.extract (D.data t)).compact⟩ :=
      get_record (primes n) (fun t => (⟨chosen D.trace t, (Number.extract (D.data t)).compact⟩ : Σ m : ℕ, Data D.I D.x D.y D.k m))
    rw [eq]
    exact Data.compact_valid _ (Number.valid (D.data j))
  · funext j
    simp only [Entry.modulus,Entry.cell,page,get_record]

def flatten (D : Catalog n C L ρ) : Book n :=
  ⟨depths n,record (depths n) (fun i => page (D.row i))⟩

theorem flatten_valid (D : Catalog n C L ρ) : (flatten D).Valid C L ρ := by
  refine ⟨D.large,D.time,D.reserve,D.lo,D.hi,?_⟩
  intro i
  have eq : (flatten D).row = fun t => page (D.row t) := get_record (depths n) (fun t => page (D.row t))
  rw [eq]
  exact page_valid (D.row i)

theorem finite_catalog (supply : BaseSupply n C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) : ∃ b : Book n, b.Valid C L ρ := by
  obtain ⟨D⟩ := supply.catalog hn hc hk lo hi
  exact ⟨flatten D,flatten_valid D⟩

end ThinMatmul.BudgetTransfer.Flat
