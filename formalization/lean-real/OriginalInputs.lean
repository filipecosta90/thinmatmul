import ThinMatmulReal
import ThinMatmul.UnpaddedTable

/-! Appendix H. A single padding factor suffices in the storage estimate
and in the scan cost, even when the tensor power is unbounded. -/
namespace ThinMatmul.WindowPower.Unpadded
open WeightedScan RealScores Layer GradedMoments
universe u
variable {J S : Type} [DecidableEq J] [DecidableEq S]
  {K : Type u} [Lean.Grind.CommRing K] {P D t : ℕ} {γ R : ℝ}

private theorem loss {m p : ℕ} (ht : 0 < t) (hγ : 0 < γ)
    (hD : 1 ≤ D) (pad : p ≤ m*D) (few : 1 < t → 2*(D:ℝ) ≤ Real.exp γ) :
    (1 < t → (p:ℝ)*Real.exp (-γ)*2 ≤ m) ∧
      ((p:ℝ)*Real.exp (-γ))^t ≤ (m:ℝ)^t*D := by
  have hs : (p:ℝ) ≤ m*(D:ℝ) := by exact_mod_cast pad
  have small (h : 1 < t) : (p:ℝ)*Real.exp (-γ)*2 ≤ m := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div,(div_le_iff₀ (Real.exp_pos _))]
    nlinarith [mul_le_mul_of_nonneg_left (few h) (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨small,?_⟩
  rcases eq_or_lt_of_le (show 1 ≤ t from ht) with h | h
  · rw [← h,pow_one,pow_one]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))).trans hs
  · have le : (p:ℝ)*Real.exp (-γ) ≤ m := by
      linarith [small h, show 0 ≤ (p:ℝ)*Real.exp (-γ) by positivity]
    exact (pow_le_pow_left₀ (by positivity) le t).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hD))

theorem original_inputs (a : Layout J S) (fs : List (Step K S P))
    (bs : List (Band S ℝ)) (n : ℕ) (pos : 0 < γ) (upper : γ ≤ R) (ht : 0 < t)
    (hD : 1 ≤ D) (pad : a.slots.size ≤ a.orig.size * D)
    (few : 1 < t → 2*(D:ℝ) ≤ Real.exp γ) (cap : Bounded bs n γ R)
    (moment : Moments bs a.slots γ n exponential) :
    ∀ c : Code K γ R t, ∀ B ≥ t,
      (cost a fs bs n c B:ℝ)*γ ≤
        ((visits bs * (2*100*16*2305*B*a.orig.size^t*overhead P fs.length D):ℕ):ℝ)*R ∧
      ∀ X : Fin B → List J → K,
        let data := fill a fs bs n c X
        (data.length:ℝ) ≤ (visits bs:ℝ)*2*(a.orig.size:ℝ)^t*D*Real.exp (-(t*γ)) ∧
        data = Table.fill fs bs a.slots a.distinct n c (fun i => padded a t (X i)) := by
  intro c
  obtain ⟨mass,count⟩ := loss ht pos hD pad few
  refine fun B many => ⟨cost_bound a fs bs n c pad exponential pos upper ht mass many moment,?_⟩
  intro X
  have same := same_table a fs bs n c X (pos.trans_le upper) cap
  refine ⟨?_,same⟩
  rw [same,Table.size,cacheSlots_length,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  refine (cache_count bs a.slots t γ n exponential moment).trans ?_
  rw [mul_assoc ((visits bs:ℝ)*2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left count (by norm_num)) (by positivity)

end ThinMatmul.WindowPower.Unpadded
