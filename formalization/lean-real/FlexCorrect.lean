import FlexControl

/-! Changing the proportion cancels the first-order error in the
occupation time. Only a quadratic loss and two fluctuation terms remain. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}

theorem kappa_move {u : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (rl : 0 ≤ ρ) (ru : ρ ≤ 1) :
    |κ u-κ ρ| ≤ 2*|u-ρ| := by
  have eq : κ u-κ ρ = 2*(u-ρ)*(1-u-ρ) := by unfold κ;ring
  have b : |1-u-ρ| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [eq,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by positivity) b

theorem corrected {u g e N : ℝ}
    (ul : 0 ≤ u) (uu : u ≤ 1) (rl : 0 ≤ ρ) (ru : ρ ≤ 1) (cp : 0 ≤ C)
    (p : |u-ρ| * √(N*L) ≤ 2*A*L) (q : (u-ρ)^2*N ≤ 4*A^2*L)
    (near : |e| + |T-N/2| ≤ C*√(N*L))
    (corr : |g+(2*u-1)*e-κ u*T| ≤ C*L) :
    κ ρ*T - (C+8*A*C+4*A^2)*L ≤ g+(2*ρ-1)*(e+(u-ρ)*N) := by
  have u₁ : |(κ u-κ ρ)*(T-N/2)| ≤ 4*A*C*L := by
    rw [abs_mul]
    have f := mul_le_mul (kappa_move ul uu rl ru)
      (show |T-N/2| ≤ C*√(N*L) by linarith only [near,abs_nonneg e])
      (abs_nonneg _) (by positivity)
    linarith only [f,mul_le_mul_of_nonneg_right p cp]
  have u₂ : |2*(u-ρ)*e| ≤ 4*A*C*L := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have f := mul_le_mul_of_nonneg_left
      (show |e| ≤ C*√(N*L) by linarith only [near,abs_nonneg (T-N/2)]) (abs_nonneg (u-ρ))
    linarith only [f,mul_le_mul_of_nonneg_right p cp]
  have eq : g+(2*ρ-1)*(e+(u-ρ)*N)-κ ρ*T =
      (g+(2*u-1)*e-κ u*T)+(κ u-κ ρ)*(T-N/2)-(u-ρ)^2*N-2*(u-ρ)*e := by
    unfold κ
    ring
  linarith only [eq,q,(abs_le.mp u₁).1,(abs_le.mp u₂).2,(abs_le.mp corr).1]

theorem Good.correct {g f R : ℝ} (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M)
    (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L)
    (near : |f-σ ρ d s w V*n d s w| + |R-(n d s w:ℝ)/2| ≤ C*√(n d s w*L))
    (corr : |g+(2*σ ρ d s w V-1)*(f-σ ρ d s w V*n d s w)-κ (σ ρ d s w V)*R| ≤ C*L) :
    κ ρ*R-(C+8*A*C+4*A^2)*L ≤ g+(2*ρ-1)*(f-ρ*n d s w) := by
  have dp := sc.dp
  obtain ⟨p,q⟩ := h.product sc big wl l
  obtain ⟨u,v⟩ := h.target sc lo hi big wl l
  exact (corrected (by linarith only [u,dp]) (by linarith only [v,dp])
    (by linarith only [lo,dp]) (by linarith only [hi,dp]) (zero_le_one.trans sc.cp)
    p q near corr).trans_eq (by ring)

end ThinMatmul.Border.Flex
