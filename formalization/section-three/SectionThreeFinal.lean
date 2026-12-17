import SectionThreeWidth

/-! The deduction in Section 3. All constants and the cutoff are fixed
before the coefficient field. For the finite initial range we use the
ordinary product, and thereafter the same program has both bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.SectionThree
open GroupedRect GroupedWidth OneGrid Real Filter
noncomputable section
universe u
variable {β : ℝ}

/-- Precisely the list assertion of Lemma 3.2. -/
def Lists : Prop :=
  ∀ {η : ℝ}, 0 < η → η < 1/2 →
    ∃ c W : ℝ, 0 < c ∧ 0 < W ∧ ∀ᶠ L : ℝ in atTop, ∀ (K : Type u) [Field K],
      OneGrid.Available K L η c W

theorem eventually_grouped (lists : Lists.{u}) (h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (ξ : ℝ) (C : ℕ), 0 < ξ ∧ ∀ᶠ N : ℕ in atTop, ∀ (K : Type u) [Field K],
      ∃ P : BlockProgram K N N ⌊(N:ℝ)^β⌋₊, P.Correct ∧ P.work ≤ C*N^2 ∧
        (P.products:ℝ) ≤ (N:ℝ)^2*(1+766*(N:ℝ)^(-ξ)) := by
  let δ := 1/2-β
  let η := δ/1048576
  have hδ : 0 < δ := sub_pos.mpr hβ
  have small : δ ≤ 1/2 := sub_le_self _ h₀
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨c,W,hc,hw,supply⟩ := lists hη (by unfold η; linarith)
  have castN := tendsto_natCast_atTop_atTop (R := ℝ)
  have high := (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (26:ℝ))
  have data := (tendsto_rpow_atTop (by linarith : 0 < 1-δ)).eventually supply
  refine ⟨min ((1-δ)*c) η,2400000000008+16*⌈W⌉₊,
    lt_min (mul_pos (by linarith) hc) hη,?_⟩
  filter_upwards [castN.eventually data,castN.eventually high,
    castN.eventually (ShortGrouping.enough_arrays hδ),castN.eventually (eventually_ge_atTop (1:ℝ))]
    with N avail large arrays one
  intro K _
  exact from_list (avail K) one hδ small (by unfold δ; ring) rfl hc hw rfl rfl large arrays

theorem of_lists (lists : Lists.{u}) (h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (saving : ℝ) (W R : ℕ), 0 < saving ∧
      ∀ (K : Type u) [Field K] (N : ℕ), 2 ≤ N →
      ∃ C : Program K N ⌊(N:ℝ)^β⌋₊, C.Correct ∧ C.work ≤ W*N^2 ∧
        (C.products:ℝ) ≤ (N:ℝ)^2*(1+R*(N:ℝ)^(-saving)) := by
  obtain ⟨s,C,hs,large⟩ := eventually_grouped lists h₀ hβ
  obtain ⟨M,build⟩ := eventually_atTop.mp large
  let W := max C (2*M)
  let R := ⌈max 766 ((M:ℝ)^(1+s))⌉₊
  have bound : max 766 ((M:ℝ)^(1+s)) ≤ (R:ℝ) := Nat.le_ceil _
  refine ⟨s,W,R,hs,?_⟩
  intro K _ N hN
  by_cases h : M ≤ N
  · obtain ⟨P,ok,work,prod⟩ := build N h K
    refine ⟨.crop le_rfl P,Program.crop_correct le_rfl P ok,?_,?_⟩
    · exact work.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · have le : (766:ℝ) ≤ R := (le_max_left _ _).trans bound
      exact prod.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right le (by positivity)) _) (sq_nonneg _))
  · have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have fit : ⌊(N:ℝ)^β⌋₊ ≤ N := Nat.floor_le_of_le
      ((Real.rpow_le_rpow_of_exponent_le one (show β ≤ 1 by linarith)).trans (Real.rpow_one _).le)
    have small : (N:ℝ) ≤ M := by exact_mod_cast (show N ≤ M by omega)
    have work : 2*(M:ℝ) ≤ W := by exact_mod_cast (show 2*M ≤ W from le_max_right _ _)
    obtain ⟨hw,hp⟩ := GroupedWidth.direct_cost (K := K) hN fit small work
      ((le_max_right _ _).trans bound) hs
    exact ⟨.direct,Program.direct_correct,by exact_mod_cast hw,hp⟩

/-- Theorem 1.1 from Lemmas 2.2 and 3.2. The current source of Lemma 3.2
is the square list obtained from the integral construction. -/
theorem fixed (h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (saving : ℝ) (W R : ℕ), 0 < saving ∧
      ∀ (K : Type u) [Field K] (N : ℕ), 2 ≤ N →
      ∃ C : Program K N ⌊(N:ℝ)^β⌋₊, C.Correct ∧ C.work ≤ W*N^2 ∧
        (C.products:ℝ) ≤ (N:ℝ)^2*(1+R*(N:ℝ)^(-saving)) :=
  of_lists.{u} (fun lo hi => OneGrid.finite_list lo hi) h₀ hβ

end
end ThinMatmul.SectionThree
