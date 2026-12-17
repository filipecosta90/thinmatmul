import SectionThreeList
import SectionThreeUniform
import SectionThreeScale

/-! The polynomial construction of Lemma 3.2. The base, degree cap
and number of boundaries are independent of L and of the field. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Filter

theorem polynomial_list {η : ℝ} (lo : 0 < η) (hi : η < 1/2) :
    ∃ (b k R H q : ℕ) (c W : ℝ), 2 ≤ b ∧ 0 < c ∧ 0 < W ∧
      ∀ᶠ L : ℝ in atTop, ∃ d : ℕ, ∀ (K : Type) [Field K],
        Nonempty (Short K b k R H d ⌊η/16*d⌋₊ q L η c W) := by
  have pos : 0 < η/16 := by positivity
  have upper : η/16 < 1/2 := by linarith
  obtain ⟨b,⟨⟨k,R,D,low,_,kb,enough,small,seed⟩,large⟩,hb⟩ :=
    (((Border.uniform_border_seed.{0} pos upper pos).and (large_base pos)).and
      (eventually_ge_atTop 2)).exists
  obtain ⟨q,c,W,hc,hw,all⟩ := list_from_seed lo hi rfl hb large low kb enough small seed
  exact ⟨b,k,R,_,q,c,W,hb,hc,hw,scale hb _ all⟩

end ThinMatmul.SectionThree
