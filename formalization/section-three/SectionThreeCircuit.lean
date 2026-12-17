import SectionThreePolynomial
import SectionThreeCompile
import SectionThreeTests
import SectionThreeAvailable
import SectionThreeFinal

/-! Theorem 1.1 through the polynomial construction of Section 3.
All linear maps in the bound belong to the program being evaluated. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace ThinMatmul.SectionThree
open Filter GroupedWidth
noncomputable section

theorem polynomial_lists : Lists.{0} := by
  intro η lo hi
  obtain ⟨b,k,R,H,q,c,W,_,hc,_,supply⟩ := polynomial_list lo hi
  let V : ℝ := ((1 + 8*⌈W⌉₊ : ℕ):ℝ)
  have hV : 0 < V := by unfold V; positivity
  refine ⟨c,⌈V⌉₊,hc,by exact_mod_cast Nat.ceil_pos.mpr hV,?_⟩
  filter_upwards [supply] with L build
  intro K inst
  obtain ⟨d,forField⟩ := build
  obtain ⟨s⟩ := forField K
  apply s.available (V := V)
  intro t ht
  unfold V
  rw [Nat.ceil_natCast]
  exact s.compile t (all_tests s t ht)

theorem polynomial_fixed {β : ℝ} (h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (saving : ℝ) (W R : ℕ), 0 < saving ∧
      ∀ (K : Type) [Field K] (N : ℕ), 2 ≤ N →
      ∃ C : Program K N ⌊(N:ℝ)^β⌋₊, C.Correct ∧ C.work ≤ W*N^2 ∧
        (C.products:ℝ) ≤ (N:ℝ)^2*(1+R*(N:ℝ)^(-saving)) :=
  of_lists polynomial_lists h₀ hβ

end
end ThinMatmul.SectionThree
