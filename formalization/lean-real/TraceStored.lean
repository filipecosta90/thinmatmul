import TraceArchive
import TraceBudget

namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale WordRAM.Flat
variable {n n₁ n₂ L C d : ℕ} {A : ℝ}

theorem disk_table (M : Menu n n₁ n₂ C L)
    (ok : ∀ {l} (p : Station l C L), Writes (rated M.cap M.price p)) :
    ∃ D, ∀ t ∈ M.routines, FitsDisk D t := by
  obtain ⟨D,x,y,z⟩ := joint n n₁ n₂ L M.cap
  have cp : 0 ≤ M.cap := by
    rw [M.price]
    exact le_trans (by positivity) (le_max_left _ _)
  refine ⟨D,?_⟩
  intro t member
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp member
  obtain ⟨⟨b,c⟩,bc,rfl⟩ := List.mem_map.mp h
  exact disk_next x _ a.cat.lo a.cat.hi cp (ok a)
    (disk_next y _ b.cat.lo b.cat.hi cp (ok b)
      (disk_next z _ c.cat.lo c.cat.hi cp (ok c) (disk_start _)))

theorem space_poly {f : ℕ → ℕ} (p : Poly f) : Poly (fun N => space (f N)) := by
  unfold space
  repeat' first | apply Poly.add | apply Poly.mul | apply Poly.constant | exact p

theorem disk_poly (D d : ℕ) {f : ℕ → ℕ} (p : Poly f) : Poly (fun N => disk D (f N) d) := by
  induction d with
  | zero => exact ((Poly.constant _).add p).add p
  | succ d ih => exact ((p.add p).add (space_poly (p.power (2+4*D)))).add ih

theorem all_storage (M : Machine)
    (ok : ∀ {l} (p : Station l M.J M.L), Writes (rated M.table.cap M.table.price p)) :
    ∃ k : ℕ, ∀ a b, 0 < a → 0 < b → ∀ t ∈ M.table.routines, ∀ xs ∈ trials 3 (a*b),
      ∀ p, t a b xs = some p → (extract p.plan).size ≤ (a*b+2)^k := by
  obtain ⟨D,h⟩ := disk_table M.table ok
  obtain ⟨k,g⟩ := disk_poly D 3 ((Poly.constant 8).mul Poly.linear)
  refine ⟨k,?_⟩
  intro a b ha hb t ht xs hx p eq
  have h₀ : a*b ≤ 8*(a*b) := Nat.le_mul_of_pos_left _ (by decide)
  exact (h t ht hx le_rfl ((Nat.le_mul_of_pos_right _ hb).trans h₀)
    ((Nat.le_mul_of_pos_left _ ha).trans h₀) eq).trans (g _)

end ThinMatmul.Cascade.Compile
