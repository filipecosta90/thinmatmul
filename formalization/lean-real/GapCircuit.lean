import GapUniform
import FullTransfer

/-! Quantitative circuit bounds below the dual threshold. The corrected
scale for small inputs uses bounded widening on the same panels. -/
namespace ThinMatmul.Cascade
open Real
noncomputable section
variable {δ ρ ε K R : ℝ} {N : ℕ}

theorem Below.rect (hn : 2 ≤ N) (h : Below ρ (logb 2 (N:ℝ)) ε K (R*penalty ε)) :
    ∃ P : Straight.MM ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊ ⌊(N:ℝ)^(κ ρ-ε)⌋₊,
      P.Correct ∧ (P.work:ℝ) ≤ (N:ℝ)^2*(2:ℝ)^(R*penalty ε) ∧
        (P.products:ℝ) ≤ (N:ℝ)^2*(1+(2:ℝ)^(R*penalty ε)*(N:ℝ)^(-(ε^3/K))) := by
  have np : 0 < N := by omega
  have pow (a : ℝ) : (N:ℝ)^a = (2:ℝ)^(a*logb 2 (N:ℝ)) := by
    rw [mul_comm a,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb
      (by norm_num : (0:ℝ) < 2) (by norm_num) (by positivity : (0:ℝ) < N)]
  rw [pow (2*(1-ρ)),pow (2*ρ),pow (κ ρ-ε),pow (-(ε^3/K)),← Real.rpow_two (N:ℝ),pow 2]
  obtain ⟨P,v,b⟩ := h
  exact ⟨P,v,b.work,b.products⟩

/-- Both price bounds hold for the same dimension-dependent integer
circuit. The constant depends only on the compact interval. -/
theorem below_threshold (hd : 0 < δ) (hh : δ ≤ 1/2) :
    ∃ R K : ℝ, 1 ≤ R ∧ 1 ≤ K ∧ ∀ ρ ε : ℝ, δ ≤ ρ → ρ ≤ 1-δ →
      0 < ε → ε ≤ κ ρ → ∀ N : ℕ, 2 ≤ N →
      ∃ P : Straight.MM ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊ ⌊(N:ℝ)^(κ ρ-ε)⌋₊,
        P.Correct ∧ (P.work:ℝ) ≤ (N:ℝ)^2*(2:ℝ)^(R*penalty ε) ∧
          (P.products:ℝ) ≤ (N:ℝ)^2*(1+(2:ℝ)^(R*penalty ε)*(N:ℝ)^(-(ε^3/K))) := by
  obtain ⟨R,K,r,k,all⟩ := (BudgetTransfer.three_step_circuit hd hh le_rfl).below_log hd
  refine ⟨R,K,r,k,fun ρ ε lo hi he small N hn => ?_⟩
  exact Below.rect hn (all ρ ε _ lo hi he small (logb_nonneg (by norm_num)
    (by exact_mod_cast (show 1 ≤ N by omega))))

end
end ThinMatmul.Cascade
