import StraightCatalogBatch

/-! The table, fixed before q, suffices for every tensor length. Reading
a row requires two integer ceilings. All casts and log estimates live in
the certificates of the code returned below. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain RunLoans
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q C d t L : ℕ} {ρ A : ℝ}

private def powerFamily {I x y k : ℕ} (m : choices n → ℕ)
    (D : ∀ j, FixedSeed n d I x y k C (m j)) (fit : Fits I x y k)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d)
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (coeff : ∀ (e : choices n → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
      let c := Select.coefficients m e
      (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
        ∀ j, (c j).natAbs ≤ 2^(28*Population.ell n + 2*(commonBits n * E))) :
    IntegerCode n q (I^t) (x^t) (y^t) (k^t) (finalCost C) := by
  let generated := fun j => (D j).seed.sourceCode (D j).bands
    (D j).sound hn hc p fit (size j).2 (D j).small
  obtain ⟨one,small⟩ := coeff (fun j => (generated j).1.exponent) _ (fun j => (generated j).1.power)
  exact IntegerCode.assemble m generated size one small hn p.many
    (le_min (Nat.pow_le_pow_left (le_min_iff.mp fit.fits).1 _)
      (Nat.pow_le_pow_left (le_min_iff.mp fit.fits).2 _))

namespace CatalogRow
variable (D : CatalogRow n d C L ρ)

def integer (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) :
    IntegerCode n q (D.I^t) (D.x^t) (D.y^t) (D.k^t) (finalCost C) := by
  have law := order_code D.trace hn (by simp) (roots p).1 (roots p).2
  exact powerFamily (chosen D.trace) D.data D.fits hn hc p
    (fun j => ⟨(law.1 j).1,law.2.1 j⟩) law.2.2.2

def build (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d) :
    Realized n q L ρ (catalogCost L C) := by
  let g := D.integer hn hc p
  let F : Formula := ⟨D.I^t,D.x^t,D.y^t,D.k^t,g.r,g.e,g.list⟩
  have large : finalCost C ≤ catalogCost L C := le_max_right _ _
  have ha : 6*(L:ℝ)+4 ≤ catalogCost L C := le_max_left _ _
  have up := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) q)
  refine ⟨F,⟨g.valid,?_,?_,?_,?_,?_,list_small g.cost large⟩,?_⟩
  · exact ⟨pow_pos D.fits.copies _,pow_pos D.fits.nonempty _,le_min
      (Nat.pow_le_pow_left (le_min_iff.mp D.fits.fits).1 _)
      (Nat.pow_le_pow_left (le_min_iff.mp D.fits.fits).2 _)⟩
  · have e := tilt_copies (by simp) hn hk p D.trace
    simp only [F,D.count,Nat.cast_pow]
    exact e.2.2.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity))
  · simp only [F,D.rows]
    exact (D.dims.asymmetric lo hi (by simp) hn p).1.trans up
  · simp only [F,D.cols]
    exact (D.dims.asymmetric lo hi (by simp) hn p).2.1.trans up
  · simp only [F,D.width]
    exact (D.dims.asymmetric lo hi (by simp) hn p).2.2.trans up
  · intro u v room
    obtain ⟨G,r,s,z,left,right⟩ := g.batch u v room
    refine ⟨G,r,s,z,?_,right.trans (mul_le_mul_of_nonneg_left (raise_cost large _) area_pos)⟩
    rw [wide_zero]
    exact left.trans (mul_le_mul_of_nonneg_left (raise_cost large _)
      (mul_nonneg (by positivity) area_pos))

end CatalogRow

def Catalog.select (cat : Catalog n C L ρ) (q : ℕ) (hq : Φ n ≤ q) : DepthIndex n :=
  let p := parameters cat.large hq
  ⟨⟨ScanCost.cutoff q (ScanCost.cutoff q (n^5)),Nat.lt_succ_of_le p.shapes.2.1⟩,p.shapes.1⟩

def Catalog.build (cat : Catalog n C L ρ) (q : ℕ) (hq : Φ n ≤ q) :
    Realized n q L ρ (catalogCost L C) :=
  (cat.row (cat.select q hq)).build cat.large cat.time cat.reserve cat.lo cat.hi
    (t:=ScanCost.cutoff q (n^5)) (parameters cat.large hq)

end ThinMatmul.BudgetTransfer
