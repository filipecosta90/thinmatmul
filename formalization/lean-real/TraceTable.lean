import TraceWork
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale
variable {n n₁ n₂ L C D : ℕ} {A : ℝ}

theorem joint (n n₁ n₂ L : ℕ) (A : ℝ) :
    ∃ D, Degree n L A D ∧ Degree n₁ L A D ∧ Degree n₂ L A D := by
  obtain ⟨a,i⟩ := degree_exists n L A
  obtain ⟨b,j⟩ := degree_exists n₁ L A
  obtain ⟨c,k⟩ := degree_exists n₂ L A
  have lift {m r : ℕ} (d : Degree m L A r) (le : r ≤ a+b+c) : Degree m L A (a+b+c) :=
    ⟨d.size.trans (Nat.cast_le.mpr le),d.copies.trans (Nat.cast_le.mpr le),
      d.sides.trans (Nat.cast_le.mpr le)⟩
  exact ⟨_,lift i (by omega),lift j (by omega),lift k (by omega)⟩

theorem fixed (M : Menu n n₁ n₂ C L) :
    ∃ D, ∀ t ∈ M.routines, Bounded D t := by
  obtain ⟨D,x,y,z⟩ := joint n n₁ n₂ L M.cap
  have cp : 0 ≤ M.cap := by
    rw [M.price]
    exact le_trans (by positivity) (le_max_left _ _)
  refine ⟨D,?_⟩
  intro t member
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp member
  obtain ⟨⟨b,c⟩,bc,rfl⟩ := List.mem_map.mp h
  exact next x _ a.cat.lo a.cat.hi cp
    (next y _ b.cat.lo b.cat.hi cp (next z _ c.cat.lo c.cat.hi cp (base _)))

/-- Bound even a rejected trial. The call that builds the final program
precedes the comparison with the requested gate counts. -/
theorem Machine.every_trial (M : Machine) :
    ∃ D, ∀ a b, 0 < a → 0 < b → ∀ t ∈ M.table.routines, ∀ xs ∈ trials 3 (a*b),
    ∀ p, t a b xs = some p → p.plan.emit.P.work ≤ envelope D (8*(a*b)) 3 := by
  obtain ⟨D,h⟩ := fixed M.table
  refine ⟨D,?_⟩
  intro a b ha hb t ht xs hx p eq
  have h₀ : a*b ≤ 8*(a*b) := Nat.le_mul_of_pos_left _ (by decide)
  exact h t ht hx le_rfl ((Nat.le_mul_of_pos_right _ hb).trans h₀)
    ((Nat.le_mul_of_pos_left _ ha).trans h₀) eq

end ThinMatmul.Cascade.Compile
