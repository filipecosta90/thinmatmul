import StraightAlgebraPass
import FiniteCatalog

/-! Count all stored instructions of the three signed networks
constructed by the finite table compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q C d t L u v : ℕ} {ρ : ℝ}

theorem Entry.visits (D : Entry n) (h : D.Valid d C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d)
    (room : q ≤ u*v) : VisitBound ((D.integer h hn hc p).batch u v room).1 := by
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
  have fit := le_min (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).1 t)
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).2 t)
  have heq : D.integer h hn hc p =
      IntegerCode.assemble D.modulus generated law.1 one small hn p.many fit := by rfl
  rw [heq]
  exact gate_pass D.modulus generated law.1 one small hn p.many fit room

def receipt (R : Realized n q L ρ (catalogCost L C)) (room : q ≤ u*v) :=
  VisitBound ((R.batch u v room).1)

theorem Entry.visits_up (D : Entry n) (h : D.Valid d C L ρ) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (p : WideList.Parameters n (Φ n) q t d) (room : q ≤ u*v) :
    receipt (D.build h hn hc hk lo hi p) room := by
  have bound := Entry.visits D h hn hc p room
  unfold Entry.build
  exact bound

theorem Book.visits (b : Book n) (h : b.Valid C L ρ) (hq : Φ n ≤ q) (room : q ≤ u*v) :
    receipt (b.build h q hq) room := by
  unfold Book.build
  exact (b.row (Book.select h.large q hq)).visits_up (h.rows _) h.large h.time h.reserve
    h.lo h.hi (parameters h.large hq) room

end ThinMatmul.BudgetTransfer.Flat
