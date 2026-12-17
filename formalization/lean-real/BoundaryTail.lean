import BoundaryBalanced

/-! The mass of the chosen schedule and the gain in bits. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.Border.Tail
open Real
noncomputable section
open RealScores (logarithm)
open ActualGains (pairs)
variable {f ρ : ℝ} {n : ℕ} {a : Jobs}

def bits (a : Jobs) (w : List Bool) (i : Mark) :=
  score i (moves a) none w / Real.log 2

theorem Chosen.bounds (z : Chosen n ρ a) (hn : 2 ≤ n) (hf : Range f) :
    (∀ b ∈ moves a, Good f b ∧ Change f (1/2) (per f) b) ∧ mass f (moves a) ≤ 2*n := by
  obtain ⟨_,mesh,_,dur,_,_⟩ := Dyadic.totals logarithm hn
  obtain ⟨p,q⟩ := population (s:=a) (by rw [z.1];exact mesh) hf
  refine ⟨p,q.trans ?_⟩
  rw [z.1,pairs,dur]
  change 2*((n:ℝ)*Real.log 2) ≤ _
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end
end ThinMatmul.Border.Tail
