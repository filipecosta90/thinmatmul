import OneGridMaps

/-! From independent rectangular products to one square product.
This uses the integral construction in Appendix F. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
namespace ThinMatmul.OneGrid
open ScanCircuit MultiTensor GroupedRect FiniteFormula
open Copies (combine major minor join_split sum_blocks)
open Real Filter ShortListScale
noncomputable section
universe w
variable {K : Type w} [Field K] {N a b k u v e : ℕ} {Q : Type}

variable {η c W L : ℝ} {F : Formula}

theorem gather (K : Type w) [Field K] (h : Short.{w} (η/2) L c W F) (hw : 0 < W)
    (fit : Allow L η c (side F)) : Available K L η (saving η c) (16*(1+W)) := by
  let P := F.reduce K
  let hh := Nat.sqrt_le F.I
  let G := ShortGrid.trim P hh
  obtain ⟨ha,hb,hk,hs,cap⟩ := spans h
  have exp : 0 ≤ L^(η/2) := Real.rpow_nonneg (by linarith [fit.lo]) _
  have level : 0 ≤ L^(-c) := Real.rpow_nonneg (by linarith [fit.lo]) _
  refine ⟨side F,height F*F.x,height F*F.y,1*F.k,F.e,_,G,
    ⟨⟨?_,by simpa only [one_mul] using hk,hs⟩,ShortGrid.first_entry P hh,
     ShortGrid.correct P hh (IntegralList.integers K) (h.valid K),ha,
     (rounded ha (le_max_left ..)).1,(rounded hb (le_max_right ..)).1,?_,?_,costs K h hw fit⟩⟩
  · rw [one_mul]
    exact (Real.rpow_le_rpow_of_exponent_le fit.lo (by linarith [fit.pos] : 1/2-η ≤ 1/2-η/2)).trans h.width
  · apply le_trans _ fit.extra
    apply add_le_add_right
    change (mult F:ℝ)*F.e ≤ _
    refine (mul_le_mul_of_nonneg_left h.extras (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cap level
  · have wt : (G.wires.size:ℝ) ≤ F.t := Nat.cast_le.mpr (ShortGrid.exact_size P hh).2
    have w := wt.trans h.products
    apply le_trans _ fit.terms
    refine (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul cap (by linarith) exp (by positivity)

theorem finite_list (lo : 0 < η) (hi : η < 1/2) :
    ∃ c W : ℝ, 0 < c ∧ 0 < W ∧ ∀ᶠ L : ℝ in atTop, ∀ (K : Type w) [Field K],
      Available K L η c W := by
  obtain ⟨d,W,hd,hw,get⟩ := BudgetTransfer.three_run_short.{w} (η:=η/2) (by positivity) (by linarith)
  have pos : 0 < saving η d := lt_min (by positivity) (by positivity)
  refine ⟨saving η d,16*(1+W),pos,by positivity,?_⟩
  filter_upwards [get,eventually_ge_atTop 1,
    (tendsto_rpow_atTop pos).eventually (eventually_ge_atTop 64)] with L data hl bound
  obtain ⟨F,h⟩ := data
  exact fun K _ => gather K h hw
    ⟨hl,lo,hi,hd,bound,h.width.trans (Nat.cast_le.mpr (spans h).2.2.1)⟩
end
end ThinMatmul.OneGrid
