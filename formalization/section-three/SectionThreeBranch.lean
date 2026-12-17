import SectionThreeExpansion
import SectionThreeLetters

/-! Branch only at positions outside the chosen basis. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Finset
noncomputable section
open scoped Classical
variable {d m R k q : ℕ} {K : Type} [CommRing K]

def branches (C : Fin R → Fin m → K) (w : Word d R) :=
  univ.filter (fun v : Word d m => (∏ i, C (w i) (v i)) ≠ 0)

theorem branching {C : Fin R → Fin m → K} (w : Word d R) (S : Fin m ↪o Fin R)
    (outside : Finset (Fin d)) (small : outside.card ≤ k) (hm : 0 < m)
    (loc : ∀ j, j ∈ outside ↔ w j ∉ Set.range S)
    (kept : ∀ i j, i ≠ j → C (S i) j = 0) :
    (branches C w).card ≤ m^k := by
  have pinned : ∀ v ∈ branches C w, ∀ i, ∀ a, w i = S a → v i = a := by
    intro v hv i a ha
    by_contra h
    exact (mem_filter.mp hv).2 (prod_eq_zero (mem_univ i) (by rw [ha,kept _ _ (Ne.symm h)]))
  have bound : (branches C w).card ≤ (univ : Finset (↥outside → Fin m)).card := by
    apply card_le_card_of_injOn (fun v (i : ↥outside) => v i.val)
    · exact fun _ _ => mem_univ _
    · intro v hv u hu e
      funext i
      by_cases hi : i ∈ outside
      · exact congrFun e ⟨i,hi⟩
      · obtain ⟨a,h⟩ := not_not.mp (mt (loc i).mpr hi)
        exact (pinned v hv i a h.symm).trans (pinned u hu i a h.symm).symm
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at bound
  exact bound.trans (Nat.pow_le_pow_right hm small)

theorem expand_row (hm : 0 < m) (fit : d ≤ q*k)
    (w : Word d R) (S : Fin m ↪o Fin R)
    (outside : Finset (Fin d)) (small : outside.card ≤ k)
    (loc : ∀ j, j ∈ outside ↔ w j ∉ Set.range S)
    {P C : Fin R → Fin m → K} {L U : Fin m → Fin m → K}
    (lo : ∀ i j, i < j → L i j = 0) (up : ∀ i j, j < i → U i j = 0)
    (kept : ∀ i j, i ≠ j → C (S i) j = 0)
    (fac : ∀ i j, P i j = ∑ a, C i a * (∑ h, L a h * U h j)) :
    ∃ E : Finset (Key d m), E.card ≤ m^k * (widthBound d m k q)^2 ∧
      (∀ e ∈ E, Allowed k q e) ∧
      Represents (saved L U d k) E (powerRow P w) := by
  let F := fun v : Word d m => fun x => powerRow L v (fun u => powerRow U u x)
  have h : Represents F (branches C w) (powerRow P w) := by
    refine ⟨fun v => ∏ i, C (w i) (v i), fun x => ?_⟩
    let M := fun a j => ∑ t, L a t * U t j
    rw [powerRow,tensor_product (fun _ => C) (fun _ => M) _ (fun _ => fac)]
    unfold branches
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [tensor_product (fun _ => L) (fun _ => U) _ (fun _ _ _ => rfl)]
    by_cases e : (∏ i, C (w i) (v i)) = 0
    · simp [e]
    · rw [ite_eq_left e]; rfl
  choose T bound ok useT using fun v => triangular_pair hm fit lo up v
  refine ⟨_,(card_join (fun v _ => bound v)).trans (Nat.mul_le_mul_right _
    (branching w S outside small hm loc kept)),?_,substitute h T (fun v _ => useT v)⟩
  intro e he
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp he
  exact ok v e hv
end
end ThinMatmul.SectionThree
