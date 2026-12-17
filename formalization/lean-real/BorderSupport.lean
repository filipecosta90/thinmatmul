import BorderLedger
/-! The successor stack contains exactly the reached states. Its
transition law loses only the explicitly filtered mass. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border
variable {I J : Type} [DecidableEq J] {s F : ℕ}

theorem totalWeight.fin (l : List J) (distinct : l.Nodup) (p : J → ℝ) :
    totalWeight l p = ∑ i ∈ l.toFinset, p i := by
  induction l with
  | nil => simp [totalWeight]
  | cons i l ih =>
    obtain ⟨d,nd⟩ := List.nodup_cons.mp distinct
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using d),← ih nd]
    simp [totalWeight]

namespace Group
variable (g : Group s I J) (U : Stack I)
def reached (W : J → Box) : Stack J where
  keys := ((g.edges U).map g.key).dedup
  distinct := List.nodup_dedup _
  count := g.total U
  dots := W

theorem hit (W : J → Box) (j : J) :
    j ∈ (g.reached U W).keys ↔ ∃ z ∈ g.edges U, g.key z = j := by
  simp [reached]

theorem zero_outside {W : J → Box} {j : J} (h : j ∉ (g.reached U W).keys) (p : I → ℝ) :
    g.send U p j = 0 := by
  have nil : bucket g.key j (g.edges U) = [] := by
    rw [bucket,List.filter_eq_nil_iff]
    intro z e t
    exact h ((g.hit U W j).mpr ⟨z,e,of_decide_eq_true t⟩)
  simp [send,nil,totalWeight]

theorem all_reached [Fintype J] (W : J → Box) (p : I → ℝ) :
    totalWeight (g.reached U W).keys (g.send U p) =
      totalWeight U.keys (fun i => p i*totalWeight (g.paths i) (g.series i).prob) := by
  rw [totalWeight.fin _ (g.reached U W).distinct,← g.send_all]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ miss =>
    g.zero_outside U (W:=W) (by simpa using miss) p

theorem mass_floor [Fintype J] {τ δ : ℝ} (W : J → Box) {p : I → ℝ}
    (pos : ∀ i ∈ U.keys, 0 ≤ p i) (low : 0 ≤ τ)
    (tail : ∀ i ∈ U.keys, 1-δ ≤ totalWeight (g.paths i) (g.series i).prob) :
    (1-δ-Fintype.card J*τ)*totalWeight U.keys p ≤
      totalWeight ((g.threshold τ).reached U W).keys ((g.threshold τ).send U p) := by
  rw [all_reached,← totalWeight.factor]
  refine totalWeight.mono _ ?_
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ((tail i hi).trans (g.charged low i))) (pos i hi)

theorem mass_cap [Fintype J] (W : J → Box) {p : I → ℝ}
    (pos : ∀ i ∈ U.keys, 0 ≤ p i) :
    totalWeight (g.reached U W).keys (g.send U p) ≤ totalWeight U.keys p := by
  rw [all_reached]
  exact totalWeight.mono _ fun i hi =>
    mul_le_of_le_one_right (pos i hi) ((g.series i).mass_le (g.keep i))

theorem min_count {W : J → Box} {p : I → ℝ} {q : J → ℝ} {τ m : ℝ}
    (sharp : (g.threshold τ).Measured U ((g.threshold τ).reached U W) F p q)
    (low : 0 ≤ τ) (count : ∀ i ∈ U.keys, m ≤ U.count i)
    {j : J} (hit : j ∈ ((g.threshold τ).reached U W).keys) :
    (1-Grid.loss F)^7*m*τ/(F:ℝ)^2 ≤ ((g.threshold τ).reached U W).count j := by
  obtain ⟨⟨i,w⟩,h,rfl⟩ := ((g.threshold τ).hit U W j).mp hit
  obtain ⟨hi,hw⟩ := ((g.threshold τ).edge U i w).mp h
  have cap := sharp.survives hit hi (g.mass_of_hit τ i w hw)
  have hF : 0 < F := lt_of_lt_of_le (by decide) sharp.scale
  have pos : 0 ≤ 1-Grid.loss F := by linarith [(Grid.range sharp.scale).2]
  rw [div_le_iff₀ (by positivity),mul_comm _ ((F:ℝ)^2)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (count i hi) (pow_nonneg pos _)) low).trans cap

end Group
end ThinMatmul.Border
