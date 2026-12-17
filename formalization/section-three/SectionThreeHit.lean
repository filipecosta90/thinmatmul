import SectionThreeVolume

/-! The fraction of ordered points for which the last one lies in
the final four time units. Short intervals are taken in full. -/
set_option autoImplicit false
namespace ThinMatmul.Border.Refresh.Poisson
noncomputable section

def hitRatio (a : ℕ) (b : ℝ) : ℝ :=
  if b ≤ 4 then 1 else 1 - (1-4/b)^a

theorem hit_range (a : ℕ) (b : ℝ) : 0 ≤ hitRatio a b ∧ hitRatio a b ≤ 1 := by
  by_cases h : b ≤ 4
  · simp [hitRatio,h]
  have bp : 0 < b := by linarith
  have enough : 0 ≤ 1-4/b := sub_nonneg.mpr ((div_le_one bp).mpr (le_of_not_ge h))
  rw [hitRatio, ite_eq_right h]
  exact ⟨sub_nonneg.mpr (pow_le_one₀ enough (sub_le_self _ (by positivity))),
    sub_le_self _ (pow_nonneg enough _)⟩

end
end ThinMatmul.Border.Refresh.Poisson
