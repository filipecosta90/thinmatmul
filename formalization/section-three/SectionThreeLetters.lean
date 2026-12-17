import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-! Choose the most frequent letters of a word and index them in increasing order.
Only letters outside this set can branch in the change of basis. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Finset
variable {R m d : ℕ}

/-- The basis is selected separately for every word. Ties need no special rule. -/
theorem most_frequent (word : Fin d → Fin R) (fit : m ≤ R) :
    ∃ S : Fin m ↪o Fin R, ∃ outside : Finset (Fin d),
      (∀ j, j ∈ outside ↔ word j ∉ Set.range S) ∧
      m * outside.card ≤ (R-m)*d := by
  let freq := fun i => (univ.filter fun j => word j = i).card
  have all : (∑ i, freq i) = d := by
    simpa [freq] using (sum_fiberwise univ word (fun _ => (1:ℕ)))
  obtain ⟨T,hT,maximal⟩ := exists_max_image (powersetCard m (univ : Finset (Fin R)))
    (fun U => ∑ i ∈ U, freq i) (powersetCard_nonempty.mpr (by simpa using fit))
  have sz := (mem_powersetCard.mp hT).2
  have cmp : ∀ i ∈ Tᶜ, ∀ k ∈ T, freq i ≤ freq k := by
    intro i hi k hk
    have out := mem_compl.mp hi
    have aux : i ∉ T.erase k := fun h => out (mem_of_mem_erase h)
    have h : insert i (T.erase k) ∈ powersetCard m (univ : Finset (Fin R)) := by
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      rw [card_insert_of_notMem aux, card_erase_of_mem hk]
      have pos := card_pos.mpr (show T.Nonempty from ⟨k,hk⟩)
      omega
    have e := maximal _ h
    simp only [sum_insert aux] at e
    have he := sum_erase_add _ freq hk
    omega
  have weight : m * (∑ i ∈ Tᶜ, freq i) ≤ (R-m)*d := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ Tᶜ, d := by
        apply sum_le_sum
        intro i hi
        calc
          m * freq i = ∑ _k ∈ T, freq i := by simp [sz]
          _ ≤ ∑ k ∈ T, freq k := sum_le_sum (cmp i hi)
          _ ≤ ∑ k, freq k := sum_le_sum_of_subset (subset_univ _)
          _ = d := all
      _ = _ := by simp [card_compl,sz]
  let outside := univ.filter (fun j => word j ∈ Tᶜ)
  have eq : (∑ i ∈ Tᶜ, freq i) = outside.card := by
    simp only [freq, outside, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp [eq_comm]
  refine ⟨T.orderEmbOfFin sz,outside,?_,eq ▸ weight⟩
  intro j
  rw [range_orderEmbOfFin]
  simp [outside]

theorem rare_positions {ε : ℝ} (hm : 0 < m) (word : Fin d → Fin R)
    (fit : m ≤ R) (small : (R:ℝ) ≤ (1+ε)*m) :
    ∃ S : Fin m ↪o Fin R, ∃ outside : Finset (Fin d),
      (∀ j, j ∈ outside ↔ word j ∉ Set.range S) ∧
      (outside.card:ℝ) ≤ ε*d := by
  obtain ⟨S,T,e,h⟩ := most_frequent word fit
  refine ⟨S,T,e,?_⟩
  have p : (m:ℝ)*T.card ≤ ((R-m:ℕ):ℝ)*d := by exact_mod_cast h
  rw [Nat.cast_sub fit] at p
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by exact_mod_cast hm)
  rw [← mul_assoc]
  exact p.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d))

end ThinMatmul.SectionThree
