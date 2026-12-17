import GapRankSource

/-! The same five integer parameters work for every sufficiently
large side, every admissible positive width and every biadditive
product. The exponent on the charged search is independent of β. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
namespace ThinMatmul.WordRAM
open Real Cascade Filter
universe u v w

theorem ranked_thin :
    ∃ (k : ℕ) (R K : ℝ), 1 ≤ R ∧ 1 ≤ K ∧ ∀ β : ℝ, 0 ≤ β → β < 1/2 →
      ∃ s : IntegerSource, ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (N:ℝ)^β →
        let ε := 1/2-β
        let C := (2:ℝ)^(R*penalty ε)
        ∃ z, s.ranked N b N = some z ∧ s.searchFee N b N ≤ (N^2+2)^k ∧
          let P := z.middle.run.P
          P.Correct ∧ Works.{u,v,w} P ∧ (P.work:ℝ) ≤ (N:ℝ)^2*C ∧
            (P.products:ℝ) ≤ (N:ℝ)^2*(1+4*C*(N:ℝ)^(-(ε^3/K))) := by
  obtain ⟨k,R,K,r,g,all⟩ := ranked_source.{u,v,w} (δ:=1/2) (by norm_num) le_rfl
  refine ⟨k,R,K,r,g,?_⟩
  intro β lo hi
  let ε := 1/2-β
  obtain ⟨s,Y,ready⟩ := all ε (sub_pos.mpr hi) (by unfold ε; linarith)
  refine ⟨s,?_⟩
  filter_upwards [eventually_ge_atTop (⌈(2:ℝ)^Y⌉₊+1)] with N hn
  intro b hb width
  have hp : 0 < N := by omega
  have big : Y ≤ lg N := (le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
  have x := lg_nonneg hp
  have fit : lg b ≤ (κ (1/2)-ε)*lg N := by
    have e : κ (1/2) - ε = β := by unfold κ ε;ring
    rw [e,mul_comm β,← Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2),
      recover hb, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),recover hp]
    exact width
  have z := ready N b N hp hb hp (1/2) (lg N) le_rfl (by norm_num) x big
    (by ring) (by ring) fit
  have discount : (2:ℝ)^(-(ε^3/K*lg N)) = (N:ℝ)^(-(ε^3/K)) := by
    rw [mul_comm (ε^3/K),← mul_neg,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),recover hp]
  dsimp only at z ⊢
  rw [discount] at z
  simpa only [sq] using z

end ThinMatmul.WordRAM
