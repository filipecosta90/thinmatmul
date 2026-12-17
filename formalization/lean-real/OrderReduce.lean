import OrderLinear
namespace ThinMatmul.SmoothOrders.Select
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] (f : ι → ℕ)
theorem reduced_spec {D : ℕ} {l : List ι} (cover : ∀ i, i ∈ l) (j : ι) (h : ∀ i, 0 < f i ∧ f i ≤ D)
    (escape : ∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ f i) :
    let c := reduced f j l
    (∑ i, (f i : ℤ)*c i = 1) ∧
      ∀ i, (c i).natAbs ≤ D + 1 + Fintype.card ι * (D*D) := by
  let c := (joint f l).2
  have hc : ∑ i, (f i:ℤ)*c i = 1 := (joint_linear f l).trans (by rw [joint_one f cover escape];rfl)
  let a : ℤ := f j
  have ha : 0 < a := by unfold a; exact_mod_cast (h j).1
  let r (i : ι) := c i % a
  let k := ∑ i, (f i : ℤ)*(c i / a)
  have eq : (∑ i, (f i : ℤ)*r i) + a*k = 1 := by
    rw [← hc,show k = ∑ i, (f i : ℤ)*(c i / a) from rfl,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm a,← mul_add]
    exact congrArg ((f i : ℤ)*·) (Int.emod_add_mul_ediv _ _)
  have hr (i : ι) : 0 ≤ r i ∧ r i ≤ (D:ℤ) := by
    have hd := (h j).2
    exact ⟨Int.emod_nonneg _ ha.ne', (Int.emod_lt_of_pos _ ha).le.trans (by unfold a; exact_mod_cast hd)⟩
  have lo : 0 ≤ ∑ i, (f i : ℤ)*r i :=
    sum_nonneg (fun i _ => mul_nonneg (by positivity) (hr i).1)
  have hi : (∑ i, (f i : ℤ)*r i) ≤ (Fintype.card ι : ℤ)*(D*D : ℤ) := by
    simpa using (sum_le_card_nsmul univ (fun i => (f i : ℤ)*r i) ((D:ℤ)*D)
      (fun i _ => mul_le_mul (by exact_mod_cast (h i).2) (hr i).2 (hr i).1 (by positivity)))
  have hk : k.natAbs ≤ 1 + Fintype.card ι * (D*D) := by
    have h₁ : k.natAbs ≤ (a*k).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have main : (a*k).natAbs ≤ 1 + Fintype.card ι * (D*D) := by
      have bound : |a*k| ≤ 1 + (Fintype.card ι:ℤ)*(D*D:ℤ) := by
        rw [abs_le]; constructor <;> omega
      rw [← Int.natCast_natAbs] at bound
      exact_mod_cast bound
    exact h₁.trans main
  change (∑ i, (f i:ℤ)*(r i + if i = j then k else 0) = 1) ∧ ∀ i,
    (r i + if i = j then k else 0).natAbs ≤ _
  constructor
  · simp only [mul_add, sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    exact eq
  · intro i
    have hr' : (r i).natAbs ≤ D := by have := hr i; omega
    refine (Int.natAbs_add_le _ _).trans ?_
    split <;> omega



end ThinMatmul.SmoothOrders.Select
