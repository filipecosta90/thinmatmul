import TiltBoundary
import TiltEndpoint
import GapUniversal

/-! A single procedure fixed in advance for each compact interval.
The number of columns and the two sides are its only varying inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

open Topology SharpBoundary
universe u₁ u₂ u₃
variable {g : Engine t L} {N : ℕ} {Δ e : ℝ}

def Engine.Meets (g : Engine t L) (a b K : ℕ) (budget : ℝ) :=
  let P := (g.build a b K).P
  P.Correct ∧ Works.{u₁,u₂,u₃} P ∧ (P.work:ℝ) ≤ budget

theorem Achieved.rect (h : Achieved g ρ (logb 2 (N:ℝ)) Δ e) (pos : 0 < N) :
    g.Meets.{u₁,u₂,u₃} ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊
      ⌈(N:ℝ)^(κ ρ+Δ)⌉₊ ((N:ℝ)^(2+e)) := by
  have pow (a : ℝ) : (N:ℝ)^a = (2:ℝ)^(a*logb 2 (N:ℝ)) := by
    rw [mul_comm a,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb
      (by norm_num : (0:ℝ) < 2) (by norm_num) (by positivity : (0:ℝ) < N)]
  rw [pow (2*(1-ρ)),pow (2*ρ),pow (κ ρ+Δ),pow (2+e)]
  exact ⟨(g.build ..).ok,works (g.build ..).ok,h⟩

theorem generated_boundary (ht : 2 ≤ t) :
    ∃ g : Engine t 184921, ∀ ρ : ℝ, 1/(t:ℝ) ≤ ρ → ρ ≤ 1-1/(t:ℝ) →
      (∃ R : ℝ, 0 < R ∧ ∀ᶠ N : ℕ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
        g.Meets.{u₁,u₂,u₃} ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊
          ⌈(N:ℝ)^(κ ρ+Δ)⌉₊ ((N:ℝ)^(2+R*err Δ (logb 2 (N:ℝ))))) ∧
      (∀ (ds : ℕ → ℝ) (ε : ℝ), 0 < ε → (∀ᶠ i in atTop, 0 < ds i) →
        Tendsto ds atTop (𝓝 0) →
        Tendsto (fun N : ℕ => xi (logb 2 (N:ℝ))/ds N) atTop (𝓝 0) →
        ∀ᶠ N : ℕ in atTop, g.Meets.{u₁,u₂,u₃} ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊
          ⌈(N:ℝ)^(κ ρ+ds N)⌉₊ ((N:ℝ)^(2+(1+ε)*(ds N)^2/(2*(κ ρ)^2)))) := by
  obtain ⟨g,C,D,cp,d,ac,h⟩ := engines ht (L:=184921) le_rfl
  have hd : 0 < (1:ℝ)/t := by positivity
  refine ⟨g,?_⟩
  intro ρ lo hi
  constructor
  · obtain ⟨R,pos,bound⟩ := Engine.uniformLog h cp ac d hd lo hi
    refine ⟨R,pos,?_⟩
    filter_upwards [logSize.eventually bound,eventually_gt_atTop 0] with N w np
    exact fun Δ l r => (w Δ l r).rect np
  · intro ds ε he pos hs hξ
    have kp : 0 < κ ρ := mul_pos (mul_pos (by norm_num) (hd.trans_le lo)) (by linarith)
    have bound := Engine.sharpLog h cp ac d hd lo hi (by positivity : 0 < ε/(2*(κ ρ)^2))
      logSize pos hs hξ
    filter_upwards [bound,eventually_gt_atTop 0] with N w np
    rw [show (1+ε)*(ds N)^2/(2*(κ ρ)^2) =
      (1/(2*(κ ρ)^2)+ε/(2*(κ ρ)^2))*(ds N)^2 by ring]
    exact w.rect np

end ThinMatmul.Cascade.Compile.Guarded.First
