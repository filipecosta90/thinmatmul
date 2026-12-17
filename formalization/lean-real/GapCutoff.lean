import GapCircuit

/-! The cutoff after Theorem D.2. Crossing it absorbs the gap-dependent
factor in half the product saving on the very same program. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ThinMatmul.Cascade
open Real
noncomputable section
variable {K R ε N δ : ℝ}

theorem product_cutoff (hk : 0<K) (he : 0<ε) (hn : 0<N)
    (large : 4*√2*R*K*ε^(-(9/2:ℝ))*logb 2 (2/ε) ≤ logb 2 N) :
    (2:ℝ)^(R*penalty ε)*N^(-(ε^3/K)) ≤ N^(-(ε^3/K)/2) := by
  have factor : 4*√2*R*K*ε^(-(9/2:ℝ))*logb 2 (2/ε) =
      R*penalty ε / (ε^3/K/2) := by
    rw [Real.rpow_neg he.le, show (9/2:ℝ) = 4+1/2 by norm_num,Real.rpow_add he,
      ← Real.sqrt_eq_rpow,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      penalty,Real.sqrt_div (by norm_num : (0:ℝ)≤2)]
    field_simp
    ring
  rw [factor,div_le_iff₀ (by positivity)] at large
  have limit : (2:ℝ)^(R*penalty ε) ≤ N^(ε^3/K/2) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) large).trans_eq ?_
    rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_logb (by norm_num) (by norm_num) hn]
  refine (mul_le_mul_of_nonneg_right limit (by positivity : 0≤N^(-(ε^3/K)))).trans_eq ?_
  rw [← Real.rpow_add hn]
  congr 1
  ring

theorem below_cutoff (hd : 0<δ) (hh : δ≤1/2) :
    ∃ R K K₁ : ℝ, 1≤R ∧ 1≤K ∧ 0<K₁ ∧ K₁ = 4*√2*R*K ∧
    ∀ ρ ε : ℝ, δ≤ρ → ρ≤1-δ → 0<ε → ε≤κ ρ → ∀ N : ℕ, 2≤N →
      ∃ P : Straight.MM ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊ ⌊(N:ℝ)^(κ ρ-ε)⌋₊,
        P.Correct ∧ (P.work:ℝ) ≤ (N:ℝ)^2*(2:ℝ)^(R*penalty ε) ∧
        (P.products:ℝ) ≤ (N:ℝ)^2*(1+(2:ℝ)^(R*penalty ε)*(N:ℝ)^(-(ε^3/K))) ∧
        (K₁*ε^(-(9/2:ℝ))*logb 2 (2/ε) ≤ logb 2 N →
          (P.products:ℝ) ≤ (N:ℝ)^2*(1+(N:ℝ)^(-(ε^3/K)/2))) := by
  obtain ⟨R,K,hr,hk,supply⟩ := below_threshold hd hh
  have kp := zero_lt_one.trans_le hk
  have rp := zero_lt_one.trans_le hr
  refine ⟨R,K,4*√2*R*K,hr,hk,by positivity,rfl,?_⟩
  intro ρ ε lo hi he cap N hn
  obtain ⟨P,ok,work,products⟩ := supply ρ ε lo hi he cap N hn
  refine ⟨P,ok,work,products,fun large => products.trans ?_⟩
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  exact mul_le_mul_of_nonneg_left (add_le_add_right (product_cutoff kp he np large) _)
    (sq_nonneg _)

end
end ThinMatmul.Cascade
