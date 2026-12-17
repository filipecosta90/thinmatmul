import TiltSquare

/-! One choice of engine and amplification depth covers the full
boundary window. Its tape is read from the reoriented output. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L B m r t a b K : ℕ}

open WordRAM Topology SharpBoundary

def Engine.Boundary (g : Engine t L) (fee : ℕ → ℕ → ℕ → ℕ) (k : ℕ) :=
  Affordable fee k ∧
  (∀ ρ : ℝ, 1/(t:ℝ) ≤ ρ → ρ ≤ 1-1/(t:ℝ) →
    (∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
      Clocked g fee k ρ x Δ (2 + M*err Δ x)) ∧
    (∀ (ds : ℕ → ℝ) (ε : ℝ), 0 < ε → (∀ᶠ N in atTop, 0 < ds N) →
      Tendsto ds atTop (𝓝 0) → Tendsto (fun N : ℕ => xi (lg N)/ds N) atTop (𝓝 0) →
      ∀ᶠ N : ℕ in atTop, Clocked g fee k ρ (lg N) (ds N)
        (2 + (1/(2*(κ ρ)^2)+ε)*(ds N)^2))) ∧
  (∀ (es : ℕ → ℝ) (η : ℝ), 0 < η → η < 1 → (∀ᶠ N in atTop, 0 < es N) →
    Tendsto es atTop (𝓝 0) → Tendsto (fun N : ℕ => xi (lg N)^2/es N) atTop (𝓝 0) →
    ∀ᶠ N : ℕ in atTop, Clocked g fee k (1/2) (lg N) (gap (1-η) (es N)) (2+es N))

theorem with_extra (ht : 2 ≤ t) (extra : Charge t 184921) (ok : Joint extra) :
    ∃ (g : Engine t 184921) (B k : ℕ) (deg : CoversSeeds 184921 B),
      g.Boundary (g.fee deg extra) k := by
  obtain ⟨B,deg⟩ := Stations.available 184921
  obtain ⟨k,p⟩ := pay deg extra ok
  obtain ⟨g,C,D,cp,d,ac,h⟩ := engines ht (L:=184921) le_rfl
  have hd : 0 < (1:ℝ)/t := by positivity
  refine ⟨g,B,k,fun _ => Stations.ordinary_degree deg,p g,?_,?_⟩
  · intro ρ lo hi
    exact ⟨meter_uniform h cp ac d (p g) hd lo hi,
      fun _ _ => meter_sharp h cp ac d (p g) hd lo hi⟩
  · have half : (1:ℝ)/t ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht)
    exact fun _ _ => meter_square h cp ac d (p g) half
end ThinMatmul.Cascade.Compile.Guarded.First
