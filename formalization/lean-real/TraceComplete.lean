import TraceMeasure
import StraightAlgebraBook

/-! Aggregate the constructor charges and the inspections of every trial. -/
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale

theorem from_receipt {l L C q u v : ℕ} {ρ : ℝ}
    (R : Realized l q L ρ (catalogCost L C)) (room : q ≤ u*v)
    (h : BudgetTransfer.Flat.receipt R room) :
    let B := (R.batch u v room).val
    stored B.first ∧ stored B.right ∧ stored B.decode := h

theorem stored_book {l L C : ℕ} {ρ : ℝ}
    (b : BudgetTransfer.Flat.Book l) (valid : b.Valid C L ρ) :
    Writes (fun q h => b.build valid q h) := by
  intro q hq u v room
  exact from_receipt _ room (b.visits valid hq room)

theorem wrote {l L C : ℕ} (p : Station l C L) (A : ℝ) (e : A = catalogCost L C) :
    Writes (rated A e p) := by
  subst A
  exact stored_book _ (BudgetTransfer.Flat.flatten_valid p.cat)

theorem Machine.measured_total (M : Machine) :
    ∃ k : ℕ, ∀ a b, 0 < a → 0 < b → M.recordCost a b + M.checks a b ≤ (a*b+2)^k := by
  obtain ⟨D,h⟩ := M.charged
  obtain ⟨E,g⟩ := M.inspections (fun p => wrote p _ M.table.price)
  obtain ⟨k,t⟩ := (((Poly.linear.add (Poly.constant 2)).power D).add
    ((Poly.linear.add (Poly.constant 2)).power E))
  exact ⟨k,fun a b ha hb => (Nat.add_le_add (h a b ha hb) (g a b ha hb)).trans (t (a*b))⟩

end ThinMatmul.Cascade.Compile
