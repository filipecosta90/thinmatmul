import FiniteCompile
import StraightCatalog

/-! Every value read by the compiler is stored in the tables. Traces and
real gains occur only in the correctness certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain RunLoans
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q C d t L : ℕ} {ρ : ℝ}

def primes (n : ℕ) : Schedule (choices n) :=
  ⟨IntegralPlain.indices n,by intro i; simp [IntegralPlain.indices]⟩

structure Entry (n : ℕ) where
  I : ℕ
  x : ℕ
  y : ℕ
  k : ℕ
  table : Table (primes n).size (Σ m : ℕ, Data I x y k m)

namespace Entry
variable (D : Entry n)
def cell := get (primes n) D.table
def modulus (j : choices n) := (D.cell j).1

structure Valid (d C L : ℕ) (ρ : ℝ) : Prop where
  fits : Fits D.I D.x D.y D.k
  data : ∀ j, (D.cell j).2.Valid n d C
  origin : ∃ a : Three n d 0, DimensionsAt ρ L a ∧ D.I = actualCopies L a ∧
    D.x = final L a 1 ∧ D.y = final L a 2 ∧ D.k = final L a 0 ∧
    D.modulus = chosen a

def integer (h : D.Valid d C L ρ) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) :
    IntegerCode n q (D.I^t) (D.x^t) (D.y^t) (D.k^t) (finalCost C) := by
  have law : (∀ j, 0 < D.modulus j ∧ D.modulus j ≤ dim n) ∧
      ∀ (e : choices n → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        let c := Select.coefficients D.modulus e
        (∑ j, ((D.modulus j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ 2^(28*Population.ell n + 2*(commonBits n * E)) := by
    obtain ⟨a,_,_,_,_,_,eq⟩ := h.origin
    have w := order_code a hn (by simp) (roots p).1 (roots p).2
    rw [eq]
    exact ⟨fun j => ⟨(w.1 j).1,w.2.1 j⟩,w.2.2.2⟩
  let generated := fun j => (D.cell j).2.sourceCode hn hc p h.fits (law.1 j).2 (h.data j)
  obtain ⟨one,small⟩ := law.2 (fun j => (generated j).1.exponent) _ (fun j => (generated j).1.power)
  exact IntegerCode.assemble D.modulus generated law.1 one small hn p.many
    (le_min (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).1 _)
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).2 _))
def build (h : D.Valid d C L ρ) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d) :
    Realized n q L ρ (catalogCost L C) := by
  let g := D.integer h hn hc p
  let F : Formula := ⟨D.I^t,D.x^t,D.y^t,D.k^t,g.r,g.e,g.list⟩
  have large : finalCost C ≤ catalogCost L C := le_max_right _ _
  have ha : 6*(L:ℝ)+4 ≤ catalogCost L C := le_max_left _ _
  have up := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) q)
  refine ⟨F,⟨g.valid,?_,?_,?_,?_,?_,list_small g.cost large⟩,?_⟩
  · exact ⟨pow_pos h.fits.copies _,pow_pos h.fits.nonempty _,le_min
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).1 _)
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).2 _)⟩
  · obtain ⟨a,_,count,_⟩ := h.origin
    have e := tilt_copies (by simp) hn hk p a
    simp only [F,count,Nat.cast_pow]
    exact e.2.2.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity))
  · obtain ⟨a,dims,_,rows,_⟩ := h.origin
    simp only [F,rows]
    exact (dims.asymmetric lo hi (by simp) hn p).1.trans up
  · obtain ⟨a,dims,_,_,cols,_⟩ := h.origin
    simp only [F,cols]
    exact (dims.asymmetric lo hi (by simp) hn p).2.1.trans up
  · obtain ⟨a,dims,_,_,_,width,_⟩ := h.origin
    simp only [F,width]
    exact (dims.asymmetric lo hi (by simp) hn p).2.2.trans up
  · intro u v room
    obtain ⟨G,r,s,z,left,right⟩ := g.batch u v room
    refine ⟨G,r,s,z,?_,right.trans (mul_le_mul_of_nonneg_left (raise_cost large _) area_pos)⟩
    rw [wide_zero]
    exact left.trans (mul_le_mul_of_nonneg_left (raise_cost large _)
      (mul_nonneg (by positivity) area_pos))

end Entry

structure Book (n : ℕ) where
  depths : Schedule (DepthIndex n)
  entries : Table depths.size (Entry n)

namespace Book
variable (b : Book n)
def row := get b.depths b.entries
structure Valid (C L : ℕ) (ρ : ℝ) : Prop where
  large : 513 ≤ n
  time : 2*(3*C+2+1) ≤ n
  reserve : 10504 ≤ L
  lo : 0 ≤ ρ
  hi : ρ ≤ 1
  rows : ∀ i, (b.row i).Valid i.val.val C L ρ

def select (hn : 513 ≤ n) (q : ℕ) (hq : Φ n ≤ q) : DepthIndex n :=
  let p := parameters hn hq
  ⟨⟨ScanCost.cutoff q (ScanCost.cutoff q (n^5)),Nat.lt_succ_of_le p.shapes.2.1⟩,p.shapes.1⟩

def build (h : b.Valid C L ρ) (q : ℕ) (hq : Φ n ≤ q) :
    Realized n q L ρ (catalogCost L C) :=
  (b.row (select h.large q hq)).build (h.rows _) h.large h.time h.reserve h.lo h.hi
    (t:=ScanCost.cutoff q (n^5)) (parameters h.large hq)

end Book
end ThinMatmul.BudgetTransfer.Flat
