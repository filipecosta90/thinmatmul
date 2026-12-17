import TraceEnumerate
import TraceComplete
import FiniteDebit
import StraightAlgebraDebit
import RamDebited

/-! Total of the measured construction passes. Files that implement a
pass separately supply their own correctness and operation bounds. -/
namespace ThinMatmul.Cascade.Compile
open WordRAM

def Machine.fees (M : Machine) (a b : ℕ) :=
  (M.recordCost a b + M.checks a b) + (M.lookupCost (a*b) + M.debits (a*b) + Enumerate.footprint 3 (a*b))

/-- The final two charges refer to the finite tables used at run time.
The original catalog charges are retained as an overestimate. -/
theorem Machine.fees_bound (M : Machine) :
    ∃ k : ℕ, ∀ a b, 0 < a → 0 < b → M.fees a b ≤ (a*b+2)^k := by
  obtain ⟨k,h⟩ := M.measured_total
  obtain ⟨r,p⟩ := ((Poly.linear.add (Poly.constant 2)).power k).add
    ((M.lookup_poly.add M.debits_poly).add (Enumerate.polynomial 3))
  exact ⟨r,fun a b ha hb => (Nat.add_le_add (h a b ha hb) le_rfl).trans (p (a*b))⟩

def Machine.bill (M : Machine) : Tariff := fun a b =>
  if 0 < a ∧ 0 < b then M.fees a b else 0

theorem Machine.fits (M : Machine) : ∃ G k, M.bill.Fits G k := by
  obtain ⟨k,h⟩ := M.fees_bound
  refine ⟨3^k,k,?_⟩
  intro a b
  unfold bill
  split
  · next hpos =>
    rw [← mul_pow]
    have pos := Nat.mul_pos hpos.1 hpos.2
    exact (h a b hpos.1 hpos.2).trans (Nat.pow_le_pow_left (by omega) k)
  exact Nat.zero_le _

end ThinMatmul.Cascade.Compile
