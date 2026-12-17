import GrowBase
import GrowSurplus

/-! The extra log width of the threshold argument, then Theorem 1.3. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real
open Rate (ell)
open Fine (left right size pow goal)
open Tail.Toss (κ)
universe u
variable {δ H x y ρ U B b q : ℝ} {K : Type u} [Field K]

open Topology

theorem extra_width (hd : 0<δ) (hu : δ≤1/4) :
    ∃ C:ℝ, 1≤C ∧ ∀ U:ℝ → ℝ, (∀ᶠ y in atTop, 0 ≤ U y) →
      Tendsto (fun y => U y/√y) atTop (𝓝 0) →
      Tendsto (fun y:ℝ => C*((ell y:ℝ)^3+U y)/√y) atTop (𝓝 0) ∧
      ∀ᶠ y:ℝ in atTop, ∀ ρ:ℝ, 2*δ≤ρ → ρ≤1-2*δ → ∀ (K:Type u) [Field K],
        Bound K ρ y (U y) (2+C*((ell y:ℝ)^3+U y)/√y) := by
  obtain ⟨H,hH,avail⟩ := ordinary.{u} hd hu
  let A := 4000*(H/(8*δ^2)+10)+42
  have pos : 0 ≤ H/(8*δ^2) := by have := zero_le_one.trans hH;positivity
  refine ⟨64*A,by unfold A;linarith,?_⟩
  intro U non small
  refine ⟨margin_limit small _,?_⟩
  filter_upwards [avail,non,(margin_limit small A).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/6))] with y now up t
  rw [mul_assoc 64 A,mul_div_assoc 64]
  exact now.2.2.surplus hd now.1 hH up t.le

theorem sharp (δ : ℝ) (hd : 0<δ) (hu : δ≤1/4) : Sharp.{u} δ := by
  obtain ⟨C,hC,run⟩ := extra_width.{u} hd hu
  refine ⟨C,hC,?_⟩
  simpa only [Bound,add_zero] using
    (run (fun _ => 0) (Eventually.of_forall fun _ => le_rfl)
      (by simpa only [zero_div] using (tendsto_const_nhds (α:=ℝ)
        (f:=atTop) (x:=(0:ℝ))))).2

theorem border_threshold {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ C : ℝ, 0 < C ∧ ∀ p₁ p₂ : ℝ, a ≤ p₁ → p₁ ≤ b → p₁+p₂=2 →
      ∀ N : ℝ, 2 ≤ N → ∀ (K : Type u) [Field K],
        ∃ r : ℕ, Ranked r (multiplication K ⌈N^p₁⌉₊ ⌈N^p₂⌉₊ ⌈N^(p₁*p₂/2)⌉₊) ∧
          (r:ℝ) ≤ (2+C*Rate.h (logb 2 N)^3/√(logb 2 N))*N^2 :=
  of_sharp sharp ha hb

theorem border_square :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, k ≤ ⌈√(N:ℝ)⌉₊ →
      ∀ (K : Type u) [Field K], ∃ r : ℕ, Ranked r (multiplication K N N k) ∧
        (r:ℝ) ≤ (2+C*Rate.h (logb 2 N)^3/√(logb 2 N))*(N:ℝ)^2 :=
  square_of_sharp sharp

end ThinMatmul.Border.Grow
end
