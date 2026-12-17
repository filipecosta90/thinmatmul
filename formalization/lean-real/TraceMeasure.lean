import TraceEstimate

/-! Charge every candidate returned to the budget comparison,
including the ones that exceed the requested work or product bound. -/
namespace ThinMatmul.Cascade.Compile
open WordRAM.Flat
variable {a b : ℕ}

def inspect (a b : ℕ) (t : Runtime 3) (xs : List Entry) :=
  match t a b xs with
  | some p => inspected (extract p.plan)
  | none => 0

def Machine.checks (M : Machine) (a b : ℕ) :=
  (M.table.routines.map fun t => ((trials 3 (a*b)).map (inspect a b t)).sum).sum

theorem Machine.inspections (M : Machine)
    (ok : ∀ {l} (p : Station l M.J M.L), Writes (rated M.table.cap M.table.price p)) :
    ∃ r : ℕ, ∀ a b, 0 < a → 0 < b → M.checks a b ≤ (a*b+2)^r := by
  obtain ⟨k,h⟩ := all_storage M ok
  obtain ⟨s,t⟩ := archive_price 3 k
  obtain ⟨r,p⟩ := (Poly.constant M.table.routines.length).mul
    (((((Poly.constant 8).mul Poly.linear).add (Poly.constant 1)).power 15).mul
      ((Poly.linear.add (Poly.constant 2)).power s))
  refine ⟨r,?_⟩
  intro a b ha hb
  refine le_trans ?_ (p (a*b))
  apply sum_bounded
  intro f hf
  refine le_trans ?_ (Nat.mul_le_mul_right _ (trials_three a b))
  apply sum_bounded
  intro xs hx
  unfold inspect
  split
  · next out eq => exact t _ (h a b ha hb _ hf _ hx out eq)
  · exact Nat.zero_le _

end ThinMatmul.Cascade.Compile
