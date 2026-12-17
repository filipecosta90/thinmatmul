import TiltBoundaryLog

/-! The boundary theorem for asymmetric integer dimensions and
the upper bound for square first inputs. Each witness is one
addition, subtraction and product program. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real Filter Topology
open SharpBoundary (xi err gap)
noncomputable section

variable {ρ δ η ε e Δ : ℝ} {L N : ℕ} {ds es : ℕ → ℝ}

theorem logSize : Tendsto (fun N : ℕ => logb 2 (N:ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop

theorem Achieves.rect (h : Achieves ρ (logb 2 (N:ℝ)) Δ e) (pos : 0 < N) :
    ∃ P : Straight.MM ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊ ⌈(N:ℝ)^(κ ρ+Δ)⌉₊,
      P.Correct ∧ (P.work:ℝ) ≤ (N:ℝ)^(2+e) := by
  have pow (a : ℝ) : (N:ℝ)^a = (2:ℝ)^(a*logb 2 (N:ℝ)) := by
    rw [mul_comm a,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb
      (by norm_num : (0:ℝ) < 2) (by norm_num) (by positivity : (0:ℝ) < N)]
  rw [pow (2*(1-ρ)),pow (2*ρ),pow (κ ρ+Δ),pow (2+e)]
  exact h

/-- One work constant and size cutoff apply throughout the interval [0,1]. -/
theorem Transfer.uniform (h : Transfer δ L) (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ N : ℕ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
      ∃ P : Straight.MM ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊ ⌈(N:ℝ)^(κ ρ+Δ)⌉₊,
        P.Correct ∧ (P.work:ℝ) ≤ (N:ℝ)^(2 + R * err Δ (logb 2 (N:ℝ))) := by
  obtain ⟨R,pos,bound⟩ := h.uniformLog hd lo hi
  refine ⟨R,pos,?_⟩
  filter_upwards [logSize.eventually bound,eventually_gt_atTop 0] with N w np
  exact fun Δ l r => (w Δ l r).rect np

/-- The sharp leading constant when ξ is little-o of the positive increment. -/
theorem Transfer.sharp (h : Transfer δ L) (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (he : 0 < ε) (pos : ∀ᶠ i in atTop, 0 < ds i)
    (hs : Tendsto ds atTop (𝓝 0))
    (hξ : Tendsto (fun N : ℕ => xi (logb 2 (N:ℝ))/ds N) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop,
      ∃ P : Straight.MM ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊ ⌈(N:ℝ)^(κ ρ+ds N)⌉₊,
        P.Correct ∧ (P.work:ℝ) ≤ (N:ℝ)^(2 + (1+ε)*(ds N)^2/(2*(κ ρ)^2)) := by
  have kp : 0 < κ ρ := mul_pos (mul_pos (by norm_num) (hd.trans_le lo)) (by linarith)
  have bound := h.sharpLog hd lo hi (by positivity : 0 < ε/(2*(κ ρ)^2)) logSize pos hs hξ
  filter_upwards [bound,eventually_gt_atTop 0] with N w np
  rw [show (1+ε)*(ds N)^2/(2*(κ ρ)^2) =
    (1/(2*(κ ρ)^2)+ε/(2*(κ ρ)^2))*(ds N)^2 by ring]
  exact w.rect np

/-- Attainable square-input width, including its upward rounding. -/
theorem Transfer.square (h : Transfer δ L) (half : δ ≤ 1/2)
    (lo : 0 < η) (hi : η < 1) (pos : ∀ᶠ N in atTop, 0 < es N)
    (he : Tendsto es atTop (𝓝 0))
    (small : Tendsto (fun N : ℕ => xi (logb 2 (N:ℝ))^2/es N) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop,
      ∃ P : Straight.MM N N ⌈(N:ℝ)^(1/2+gap (1-η) (es N))⌉₊,
        P.Correct ∧ (P.work:ℝ) ≤ (N:ℝ)^(2+es N) := by
  have bound := h.squareLog half lo hi logSize pos he small
  filter_upwards [bound,eventually_gt_atTop 0] with N w np
  have z := w.rect np
  rw [show 2*(1-(1/2:ℝ)) = 1 by norm_num,show 2*(1/2:ℝ) = 1 by norm_num,
    Real.rpow_one,Nat.ceil_natCast,show κ (1/2) = 1/2 by norm_num [κ]] at z
  exact z

end
end ThinMatmul.Cascade
