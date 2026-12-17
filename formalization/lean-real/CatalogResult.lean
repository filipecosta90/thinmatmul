import CatalogBounds
import CascadeThree

/-! The same integer trial certifies the width, work and product
counts. The analytic parameters do not appear in the trial. -/
namespace ThinMatmul.Cascade.Compile
open Real BudgetTransfer ShortListScale
noncomputable section
variable {A C D ρ δ x y z H S E : ℝ} {q n u v L m d r : ℕ}

def Done (book : Book L ρ A d) (x H S E : ℝ) : Prop :=
  ∀ m : ℕ, rows ρ x * cols ρ x ≤ m → ∃ xs ∈ trials d m,
    ∃ p : Output (rows ρ x) (cols ρ x) d, book.run (rows ρ x) (cols ρ x) xs = some p ∧
      Cost (ρ:=ρ) (x:=x) p.plan.emit.P H S ∧ κ ρ*x - E ≤ logb 2 p.k


theorem stop (a : Level A C ρ x n 0 q y)
    (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (enough : 2 ≤ δ*C) (hn : 513 ≤ n) :
    Done (Book.stop (L:=L) (ρ:=ρ) (A:=A)) y (factor 1 (Φ n)) (savingFactor n q) y := by
  obtain ⟨k,_,P,cost,wide⟩ := a.terminal hd lo hi enough hn
  cases P with
  | vector =>
    intro m _
    exact ⟨[],List.mem_cons_self,Output.zero _ _,by rw [Book.run],cost,wide⟩

theorem down {t : Book L ρ A d}
    (a : Level A C ρ x n 0 q y) (b : Level A C ρ y (s n) 0 r z)
    (hc : A+42 ≤ C) (one : 1 ≤ C)
    (h : Done t y (wideFactor (s n) r 0 (A+42)) (savingFactor (s n) r) E) :
    Done t y (factor 1 (Φ n)) (savingFactor n q) E := by
  intro m hm
  obtain ⟨xs,mem,p,eq,cost,wide⟩ := h m hm
  rw [wide_zero] at cost
  refine ⟨xs,mem,p,eq,enlarge cost nonneg saving_pos ?_ ?_,wide⟩
  · unfold factor
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans a.scale.shrink
  · unfold savingFactor
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) q) one)
      (sq_nonneg (n:ℝ))).trans (a.next b).2

end
end ThinMatmul.Cascade.Compile
