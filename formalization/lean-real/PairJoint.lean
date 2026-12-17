import PairCommon
import PairMoments
import PairPrecise

/-! Lemma E.2. The second moves are fixed before choosing the sampling
bias, the coordinate, the number of roots or the rank history. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ThinMatmul.Border.Tail
open ActualGains (choices pairs)
open TiltGains (cfg onTrace)
open PackedHistory (History)
noncomputable section

theorem paired_gains {n : ℕ} {ρ : ℝ} (hn : 257 ≤ n) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    ∃ z : Dyadic.Pair → Bool,
      let a := choices z (pairs n)
      Chosen n ρ a ∧
      (∀ f : ℝ, 1/2 ≤ f → f ≤ 3/4 → ∀ i : Mark,
        let S := score i (moves a) none
        let μ := run f (moves a) S
        |μ - target n ρ f i| ≤ 4000*(1+(f-1/2)*Real.sqrt n) ∧
        run f (moves a) (fun w => (S w - μ)^2) ≤ 128*n) ∧
      (∀ s (v : History ((cfg n 0 z).run s)),
        let r := (cfg n 0 z).runTrace hn (by simp) s v
        let scale := (s:ℝ)*n*Real.log 2
        let err := 2000*((s:ℝ)+n*Population.r n)
        |onTrace 1 r - scale*(1-ρ)| ≤ err ∧
        |onTrace 2 r - scale*ρ| ≤ err ∧
        |onTrace 0 r - scale*(ρ*(1-ρ))| ≤ err) := by
  obtain ⟨z,h⟩ := indexed (by omega : 2 ≤ n) lo hi
  refine ⟨z,h,?_,h.batch hn lo hi⟩
  intro f low high i
  have h₂ : 2 ≤ n := by omega
  refine ⟨?_,h.centered h₂ ⟨low,high⟩ i⟩
  rw [expectation]
  exact h.precise h₂ lo hi ⟨low,high⟩ i

end
end ThinMatmul.Border.Tail

