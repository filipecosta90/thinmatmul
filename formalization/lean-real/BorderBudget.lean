import BorderPass
import BorderRates
import RefreshSuccess
/-! Numerical hypotheses connecting a successful toss law to one
curved polynomial root, with all feasibility tests independent of K. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Real Refresh

def quota (z : Fin 3 → ℝ) (C : ℝ) (ℓ j : ℕ) (i : Fin 3) :=
  C*(targetGain z i*j+ℓ)

def span (z : Fin 3 → ℝ) (C : ℝ) (ℓ : ℕ) (l : List ℕ) (i : Fin 3) :=
  (l.map fun j => quota z C ℓ j i + 3).sum

structure Budget (r ℓ : ℕ) (groups : List ℕ) (z : Fin 3 → ℝ) (C : ℝ)
    (H : ℕ → Box) (V W : Box) (B P : ℕ) : Prop where
  steps : 2 ≤ r
  rate : 1 ≤ C
  pos : ∀ i, 0 ≤ z i
  initial : ∀ i, 0 < V i
  width : ∀ j ∈ groups, ∀ i, 2*r ≤ H j i
  size : ∀ j ∈ groups, ∀ i,
    32*(((j*r:ℕ):ℝ)+1)*2^((1+logb 2 (2*r:ℝ))*quota z C ℓ j i) ≤ H j i
  entry : ∀ (pre post : List ℕ) (j : ℕ), groups = pre++j::post → ∀ i,
    (H j i:ℝ)^2 ≤ 2^(logb 2 (V i)+targetGain z i*pre.sum/C-C*ℓ-2*pre.length)
  exit : ∀ i, (W i:ℝ) ≤ 2^(logb 2 (V i)+targetGain z i*groups.sum-C-2*groups.length)
  order : ∀ j ∈ groups, 8*H j 0*H j 1*H j 2 ≤ P
  cap : ∀ i, logb 2 (V i) + span z C ℓ groups i ≤ B
end ThinMatmul.Border.Dyad
