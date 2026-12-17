import StraightFinal
import StraightLong
import StraightSquare

namespace ThinMatmul.Aspect
open Real (logb)
open Filter Topology
open Straight (MM)

theorem long_shapes {k : ℕ → ℝ} {m : ℕ → ℕ}
    (large : Tendsto (fun i => logb 2 (m i)) atTop atTop)
    (positive : ∀ᶠ i in atTop, 1 ≤ k i)
    (small : Tendsto (fun i => k i/(logb 2 (m i)/logb 2 (logb 2 (m i)))^(1/4:ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∃ P : MM (m i) ⌈(m i:ℝ)^k i⌉₊ (m i), P.Correct ∧
        (P.work:ℝ) ≤ (m i:ℝ)^(1+k i+(1+ε i)/(4*k i)) := by
  obtain ⟨_,_,T⟩ := all_dimensions
  exact T.long large positive small

theorem square_shapes :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ N : ℕ, 1 < N → K*ε^(-5/2:ℝ)*logb 2 (1/ε) ≤ logb 2 N →
        ∃ P : MM N N N, P.Correct ∧ (P.work:ℝ) ≤ (N:ℝ)^(9/4+ε) := by
  obtain ⟨D,h,T⟩ := all_dimensions
  let B := D*(1+4*1)
  have b : 1 ≤ B := by unfold B; linarith
  have bp : 0 < B := by linarith
  refine ⟨32*B^(5/2:ℝ),min (1/2) (1/B),by positivity,by positivity,?_⟩
  intro ε ep es N hN big
  have sm : B ≤ 1/ε := (le_div_iff₀ ep).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ bp).mp (es.trans (min_le_right ..)))
  obtain ⟨large,err⟩ := square_cutoff b ep (es.trans (min_le_left ..)) sm big
  have large' : 2*1+2 ≤ logb 2 N := by linarith
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have t := T.fixed (by linarith) le_rfl zero_lt_one zero_lt_one zero_lt_one
    ⟨le_rfl,le_rfl,le_rfl⟩ hn large'
  rw [Real.rpow_one,Nat.ceil_natCast,Shape.square.1] at t
  obtain ⟨P,ok,w⟩ := t
  exact ⟨P,ok,w.trans (Real.rpow_le_rpow_of_exponent_le hn.le (add_le_add_right err _))⟩

end ThinMatmul.Aspect
