import SectionThreeScores

/-! The polynomial scan for one sign at one boundary. The packet plan
is chosen before the field, the matrices and the inputs. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open SharedScan Polynomial
noncomputable section
open scoped Classical


theorem boundary_scans {m : ℕ} (hm : 0 < m) {ε : ℝ} (he : 0 < ε) :
    ∃ t ρ : ℝ, 0 < t ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (σ : ℝ), |σ| = 1 →
    ∀ d : ℕ, ∀ hd : 0 < d,
    let s : Fin d → Fin m → ℝ := fun _ => test ε t σ
    let γ := t*ε/2
    (∀ r : Fin d → Fin m, (d:ℝ)*γ ≤ ∑ j, s j (r j) ↔ ε*d ≤ σ*grade r) ∧
    (selected s γ : ℝ) ≤ (m:ℝ)^d * ρ^d ∧
    ∃ b : Pack d (γ/1), ∀ B ≥ d,
    ∀ (K : Type) [Field K] (A : Fin d → Fin m → Fin m → K[X]) (D : ℕ),
      (∀ i r j, (A i r j).natDegree ≤ D) →
      (bill hd s m B γ b (fun _ j => layerWork m m D j) (d*D+1) : ℝ) ≤
        40000 * B * (m:ℝ)^d * allowance m D / ((1-ρ)^2 * γ) ∧
      ∀ r : Fin d → Fin m, ε*d ≤ σ*grade r →
        ReadsCoefficients (B := B) hd hm s b A r ∧
        ∀ x : (Fin d → Fin m) → K, (evaluate A r (fun z => C (x z))).natDegree ≤ d*D := by
  obtain ⟨t,ρ,ht,hp,hs,both⟩ := tilts hm he
  refine ⟨t,ρ,ht,hp,hs,?_⟩
  intro σ hσ d hd s γ
  obtain ⟨cap,mass,g⟩ := both σ hσ
  have pos : 0 < γ := by unfold γ; positivity
  obtain ⟨size,b,ok⟩ := general hd hm s hp hs pos g (fun _ => cap) (fun _ => mass)
  refine ⟨fun r => test_iff r σ ht,?_,b,?_⟩
  · rw [← mul_pow, mul_comm (m:ℝ)]
    exact size.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))) _)
  · intro B hB K inst A D hA
    obtain ⟨work,read⟩ := (ok B hB).2 K A m D (fun _ => (Fintype.card_fin _).le) hA
    refine ⟨?_,fun r high => read r ((test_iff r σ ht).mpr high)⟩
    simpa only [Fintype.card_fin, mul_one] using work

end
end ThinMatmul.SectionThree
