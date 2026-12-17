import StraightSourceDebitSize
import PowerRow
import PowerComb

/-! Instruction count at the actual selected depth. Guarded powers
give a uniform degree, without a base-dimension loss in the exponent. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 250000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders
open Cascade.Compile (Poly)
variable {n q d C t L N D u v : ℕ} {ρ : ℝ}

def Entry.generated (e : Entry n) (h : e.Valid d C L ρ) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d) (j : choices n) :=
  (e.cell j).2.sourceCode hn hc p h.fits (e.modulus_le h hn p j) (h.data j)

def Entry.generatedSize (e : Entry n) (h : e.Valid d C L ρ) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d)
    (arrays : q ≤ u*v) (j : choices n) :=
  streamSize ((e.generated h hn hc p j).2 u v arrays).1

theorem Entry.source_size (e : Entry n) (h : e.Valid d C L ρ) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (p : WideList.Parameters n (Φ n) q t d) (deg : Degree n L (catalogCost L C) (D*n))
    (room : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N) (arrays : q ≤ u*v) (j : choices n) :
    emittedSize (e.generated h hn hc p j) arrays ≤ 6*N^(sourceDegree D C) :=
  (e.cell j).2.emittedSize hn hc p h.fits (e.modulus_le h hn p j) (h.data j)
    arrays (guarded_power p room).1 hu hv (e.base_power h hn hc hk lo hi p deg room)

def Book.sourceCount (b : Book n) (h : b.Valid C L ρ) (large : Φ n ≤ q)
    (arrays : q ≤ u*v) :=
  let i := select h.large q large
  ∑ j : choices n, (b.row i).generatedSize (h.rows i) h.large h.time (parameters h.large large) arrays j

noncomputable def sourceCap (C D N : ℕ) := N^3000*(6*N^(sourceDegree D C))

theorem sourceCap_poly (C D : ℕ) : Poly (sourceCap C D) :=
  (Poly.linear.power 3000).mul ((Poly.constant 6).mul (Poly.linear.power _))

theorem Book.source_size (b : Book n) (h : b.Valid C L ρ) (large : Φ n ≤ q)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (arrays : q ≤ u*v) :
    b.sourceCount h large arrays ≤ sourceCap C D N := by
  let i := select h.large q large
  have p : WideList.Parameters n (Φ n) q (copies n q) i.val.val := parameters h.large large
  have cnt := (common_limit (C:=C) h.large large (guarded_power p room).1).1
  have step := (b.row i).source_size (h.rows i) h.large h.time h.reserve h.lo h.hi p deg room hu hv arrays
  have news (j : choices n) : (b.row i).generatedSize (h.rows i) h.large h.time p arrays j ≤
      6*N^(sourceDegree D C) := step j
  refine le_trans ?_ (Nat.mul_le_mul_right _ cnt)
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => news j)) ?_
  simp

end ThinMatmul.BudgetTransfer.Flat
