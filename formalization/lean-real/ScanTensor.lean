import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

/-! In a partial tensor row the selected factors have already acted.
Every other digit still indexes a column. -/
namespace ThinMatmul.SharedScan
open Finset

variable {d m : ℕ} {I : Fin d → Type} {K : Type} [CommRing K]
  (A : ∀ i, I i → Fin m → K) (r : ∀ i, I i) (x : (Fin d → Fin m) → K)

noncomputable def partialRow (S : Finset (Fin d)) (c : Fin d → Fin m) : K :=
  ∑ z : Fin d → Fin m, if ∀ i, i ∉ S → z i = c i then
    (∏ i ∈ S, A i (r i) (z i)) * x z else 0

noncomputable def evaluate : K :=
  ∑ z : Fin d → Fin m, (∏ i, A i (r i) (z i)) * x z

theorem partial_empty (c : Fin d → Fin m) : partialRow A r x ∅ c = x c := by
  simp [partialRow, funext_iff.symm]

theorem partial_full (c : Fin d → Fin m) :
    partialRow A r x univ c = evaluate A r x := by
  simp [partialRow, evaluate]

theorem partial_step (S : Finset (Fin d)) (c : Fin d → Fin m) {i : Fin d} (hi : i ∉ S) :
    partialRow A r x (insert i S) c =
      ∑ j : Fin m, A i (r i) j * partialRow A r x S (Function.update c i j) := by
  unfold partialRow
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (z i)]
  · have eq : (∀ k, k ∉ S → z k = Function.update c i (z i) k) ↔
        (∀ k, k ∉ insert i S → z k = c k) := by
      constructor
      · intro h k hk
        have km : k ∉ S := fun h => hk (mem_insert_of_mem h)
        have ne : k ≠ i := by rintro rfl; exact hk (mem_insert_self ..)
        simpa only [Function.update_of_ne ne] using h k km
      · intro h k hk
        by_cases ne : k = i
        · subst k; rw [Function.update_self]
        · rw [Function.update_of_ne ne]
          exact h k (by simp [ne,hk])
    simp only [eq,prod_insert hi,mul_assoc,mul_ite,mul_zero]
  · intro j _ ne
    have bad : ¬ (∀ k, k ∉ S → z k = Function.update c i j k) := by
      intro h
      exact ne (by simpa only [Function.update_self] using (h i hi).symm)
    rw [ite_eq_right bad,mul_zero]
  · simp

theorem evaluate_add (y : (Fin d → Fin m) → K) :
    evaluate A r (fun z => x z + y z) = evaluate A r x + evaluate A r y := by
  simp only [evaluate,mul_add,sum_add_distrib]

theorem evaluate_zero : evaluate A r 0 = 0 := by
  simp [evaluate]

end ThinMatmul.SharedScan
