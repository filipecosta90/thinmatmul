import BoundaryVariance

/-! Uniform comparisons for the actual two exchange probabilities. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail
open Real
noncomputable section
variable {l : List Move} {F G : Test}
variable {f x y t b m : ℝ}

open Gains (A B A₀ B₀)
open RealScores (logarithm)
def Change (f g r : ℝ) (a : Move) :=
  0 < a.chance g ∧ a.chance g < 1 ∧
    (a.chance f-a.chance g)^2 ≤ r*a.chance f*a.chance g*(1-a.chance g)

abbrev time (t : ℝ) := Gains.step logarithm t

theorem clock (ht : 0 < t) (hu : 2*t ≤ 1) :
    t ≤ time t ∧ time t ≤ t+2*t^2 ∧ time t ≤ 2*t := by
  have h : 0 < 1-t := by linarith
  have bound := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at bound
  have top : (1-t)⁻¹ - 1 ≤ t+2*t^2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu)]
  change t ≤ -Real.log (1-t) ∧ -Real.log (1-t) ≤ _ ∧ -Real.log (1-t) ≤ _
  have lo := Real.log_le_sub_one_of_pos h
  exact ⟨by linarith,bound.trans top,by nlinarith⟩

def Range (f : ℝ) := 1/2 ≤ f ∧ f ≤ 3/4

theorem rates (ht : 0 < t) (hu : 2*t ≤ 1) (hf : Range f) :
    (t ≤ 4*A t f ∧ A t f ≤ t) ∧ (t ≤ 4*B t f ∧ B t f ≤ t) := by
  obtain ⟨l,u⟩ := hf
  have p : 0 < 1 - f*t := by nlinarith
  unfold A B
  rw [← mul_div_assoc,le_div_iff₀ p,div_le_iff₀ p]
  refine ⟨⟨?_,?_⟩,by constructor <;> nlinarith⟩
  · nlinarith [mul_nonneg (show 0 ≤ f by linarith) (sq_nonneg t)]
  · nlinarith [mul_nonneg (show 0 ≤ f*t by nlinarith) (show 0 ≤ 1-t by linarith)]

theorem reference (t : ℝ) : A t (1/2) = A₀ t ∧ B t (1/2) = B₀ t := by
  unfold A A₀ B B₀
  constructor
  · rw [show 1-(1:ℝ)/2*t = (2-t)/2 by ring,div_div_eq_mul_div]
    ring
  · ring

theorem comparison {p q c : ℝ} (ht : 0 < t) (hu : 2*t ≤ 1) (hp : 0 < p)
    (up : p ≤ t) (low : t ≤ 4*q) (hc : |c| ≤ 1)
    (eq : (q-p)^2 = (2*f-1)^2*p^2*c^2) :
    (q-p)^2 ≤ 32*(f-1/2)^2*q*p*(1-p) := by
  have hc2 : c^2 ≤ 1 := by rw [← sq_abs];nlinarith [abs_nonneg c]
  have k : p*c^2 ≤ 8*q*(1-p) := by
    have h : p ≤ 1/2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc2 hp.le]
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left k
    (show 0 ≤ 4*(f-1/2)^2*p by positivity)]

end
end ThinMatmul.Border.Tail
