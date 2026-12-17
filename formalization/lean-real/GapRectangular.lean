import GapUniversal
import Shape

/-! Undo area normalization before choosing the biadditive law. Since the
logarithmic scale is real there is no additional rounding of the base. -/
namespace ThinMatmul.Cascade
open Real Shape
noncomputable section
variable {ρ ε K R a b : ℝ}
universe u v w

theorem Below.scaled {N : ℝ} (np : 0 < N) (h : Below ρ (logb 2 N) ε K (R*penalty ε)) :
    ∃ P : Straight.MM ⌈N^(2*(1-ρ))⌉₊ ⌈N^(2*ρ)⌉₊ ⌊N^(κ ρ-ε)⌋₊,
      P.Correct ∧ (P.work:ℝ) ≤ N^2*(2:ℝ)^(R*penalty ε) ∧
        (P.products:ℝ) ≤ N^2*(1+(2:ℝ)^(R*penalty ε)*N^(-(ε^3/K))) := by
  have pow (a : ℝ) : N^a = (2:ℝ)^(a*logb 2 N) := by
    rw [mul_comm a,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb
      (by norm_num : (0:ℝ) < 2) (by norm_num) (by positivity : (0:ℝ) < N)]
  rw [pow (2*(1-ρ)),pow (2*ρ),pow (κ ρ-ε),pow (-(ε^3/K)),← Real.rpow_two N,pow 2]
  obtain ⟨P,v,b⟩ := h
  exact ⟨P,v,b.work,b.products⟩


theorem rectangular_below (ha : 0 < a) (hb : 0 < b) :
    ∃ R K : ℝ, 1 ≤ R ∧ 1 ≤ K ∧ ∀ β : ℝ, 0 ≤ β → β < threshold a b →
      ∀ N : ℝ, 1 ≤ N →
      let C := (2:ℝ)^(R * penalty (gap a b β))
      let rate := 4*(threshold a b-β)^3 / ((a+b)^2*K)
      ∃ P : Straight.MM ⌈N^a⌉₊ ⌈N^b⌉₊ ⌊N^β⌋₊, P.Correct ∧ Works.{u,v,w} P ∧
        (P.work:ℝ) ≤ N^(a+b)*C ∧ (P.products:ℝ) ≤ N^(a+b)*(1+C*N^(-rate)) := by
  obtain ⟨lo,hi,_,_,_⟩ := normalize ha hb
  let δ := min (rho a b) (1-rho a b)
  have hd : 0 < δ := lt_min lo (by linarith)
  have l : δ ≤ rho a b := min_le_left ..
  have r : rho a b ≤ 1-δ := by unfold δ; linarith [min_le_right (rho a b) (1-rho a b)]
  obtain ⟨R,K,hr,hk,h⟩ := (BudgetTransfer.three_step_circuit hd (by linarith) le_rfl).below_log hd
  refine ⟨R,K,hr,hk,?_⟩
  intro β pos thin N large C rate
  let M := N^(scale a b)
  have nn := zero_le_one.trans large
  have one : 1 ≤ M := one_le_rpow large (by unfold scale; positivity)
  obtain ⟨ep,eu,_⟩ := normalize_gap ha hb pos thin
  have data := Below.scaled (zero_lt_one.trans_le one)
    (h _ _ _ l r ep eu (logb_nonneg (by norm_num) one))
  obtain ⟨vol,a₀,b₀,row⟩ := normalized_dimensions nn ha hb pos thin
  change ∃ P : Straight.MM ⌈M^(p₁ (rho a b))⌉₊ ⌈M^(p₂ (rho a b))⌉₊
    ⌊M^(kappa (rho a b)-gap a b β)⌋₊, P.Correct ∧ (P.work:ℝ) ≤ M^2*C ∧
      (P.products:ℝ) ≤ M^2*(1+C*M^(-(gap a b β^3/K))) at data
  rw [a₀,b₀,row] at data
  obtain ⟨P,ok,work,count⟩ := data
  exact ⟨P,ok,works ok,work.trans_eq (congrArg (· * C) vol),
    count.trans_eq (normalized_products nn ha hb β K C)⟩
end
end ThinMatmul.Cascade
