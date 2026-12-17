import TiltFootprint
import TiltSupply
import TiltPlain

/-! Bound the count of signed instructions by the gate charge.
The same first-network pass works on every prime and tilt. -/
set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 6800
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q I x y k M C L : ℕ} {A ρ : ℝ}


open RunLoans Real
namespace Flat.Entry
variable {d t : ℕ} (D : Entry n)


theorem issued (u v : ℕ) (room : q ≤ u*v) (h : D.WideValid d C L M ρ) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (emit : ∀ j, D.modulus j ≤ dim n →
      Emitted (wideLimits n q (D.I^t) (D.x^t) (D.y^t) M C)
        (D.I^t) (D.x^t) (D.y^t) (D.k^t) (D.modulus j) q) :
    VisitBound (((D.fundedWide h hn hm p emit).networks u v room).val) := by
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
  let S := fun j => (generated j).1
  let N := fun j => ((generated j).2 u v room).1
  let J := fun j => (S j).piece (weights D.modulus S j)
  exact BatchBuilder.emitted J (fun j => (S j).code (weights D.modulus S j) (N j)) (indices n)
    (fun j => BatchBuilder.projected (IntegralAlgebra.tower (D.modulus j)).D (N j))

end Flat.Entry
namespace Flat
variable {d t : ℕ}

theorem verify {a b c d r e : ℕ} {F : ListForm ℤ (Target a b c d) r e} {u v : ℕ}
    (G : GroupedRect.Combine.Batch F u v) (w : VisitBound G) :
    Cascade.Compile.stored G.first ∧ Cascade.Compile.stored G.right ∧ Cascade.Compile.stored G.decode := w


end Flat
end ThinMatmul.BudgetTransfer
