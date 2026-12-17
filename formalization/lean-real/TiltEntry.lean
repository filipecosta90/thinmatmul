import TiltProjection
import TiltFactoryBase

/-! Turn one tilted page and its prime compilers into a list,
with the corrected scale for the first leg. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q I x y k M C L : ℕ} {A ρ : ℝ}


open RunLoans Real
namespace Flat.Entry
variable {d t : ℕ} (D : Entry n)

@[macro_inline] def fundedWide (h : D.WideValid d C L M ρ) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (emit : ∀ j, D.modulus j ≤ dim n →
      Emitted (wideLimits n q (D.I^t) (D.x^t) (D.y^t) M C)
        (D.I^t) (D.x^t) (D.y^t) (D.k^t) (D.modulus j) q) :
    Funded (wideLimits n q (D.I^t) (D.x^t) (D.y^t) M C) n q
      (D.I^t) (D.x^t) (D.y^t) (D.k^t) := by
  have law : (∀ j, 0 < D.modulus j ∧ D.modulus j ≤ dim n) ∧
      ∀ (e : choices n → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        let c := Select.coefficients D.modulus e
        (∑ j, ((D.modulus j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ 2^(28*Population.ell n + 2*(commonBits n * E)) := by
    obtain ⟨a,_,_,_,_,_,eq⟩ := h.origin
    have w := order_code a hn hm (roots p).1 (roots p).2
    rw [eq]
    exact ⟨fun j => ⟨(w.1 j).1,w.2.1 j⟩,w.2.2.2⟩
  let generated := fun j => emit j (law.1 j).2
  obtain ⟨one,small⟩ := law.2 (fun j => (generated j).1.exponent) _ (fun j => (generated j).1.power)
  exact Funded.forTilt (M:=M) (C:=C) D.modulus generated law.1 one small

@[macro_inline] def buildWide (h : D.WideValid d C L M ρ) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (pos : 1 ≤ M) (hk : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (p : WideList.Parameters n (Φ n) q t d)
    (S : Funded (wideLimits n q (D.I^t) (D.x^t) (D.y^t) M C) n q
      (D.I^t) (D.x^t) (D.y^t) (D.k^t))
    (large : finalCost C + wideAllowance C ≤ A) (ha : 6*(L:ℝ)+4 ≤ A) :
    Tilting n q M L ρ A := by
  have up := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) q)
  refine S.tilt hn p.many pos large ?_ ?_ ?_ ?_ ?_
  · exact ⟨pow_pos h.fits.copies _,pow_pos h.fits.nonempty _,le_min
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).1 _)
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).2 _)⟩
  · obtain ⟨a,_,count,_⟩ := h.origin
    have e := tilt_copies hm hn hk p a
    simp only [count,Nat.cast_pow]
    exact e.2.2.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity))
  · obtain ⟨a,dims,_,rows,_⟩ := h.origin
    simp only [rows]
    exact (dims.asymmetric lo hi hm hn p).1.trans up
  · obtain ⟨a,dims,_,_,cols,_⟩ := h.origin
    simp only [cols]
    exact (dims.asymmetric lo hi hm hn p).2.1.trans up
  · obtain ⟨a,dims,_,_,_,width,_⟩ := h.origin
    simp only [width]
    exact (dims.asymmetric lo hi hm hn p).2.2.trans up

end Flat.Entry
end ThinMatmul.BudgetTransfer
