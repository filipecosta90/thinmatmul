import RamWide
import StraightAspect

/-! Scale a logarithmic arithmetic bound by a fixed tensor power.
This applies with no restriction on the ordering of the dimensions. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


open Aspect (side low_side side_pos)
variable {Z C : ℕ} {p q r w : ℝ}

theorem scale_le (ht : 0 < t) (p x : ℝ) : Aspect.side (p*x) ≤ Aspect.side (p*(x/t)) ^ t := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (Aspect.low_side _) t)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (by congr 1; field_simp)

def Timed (t Z : ℕ) (p q r x w : ℝ) : Prop :=
  ∃ Q : MM (Aspect.side (p*(x/t))) (Aspect.side (q*(x/t))) (Aspect.side (r*(x/t))),
    Q.Correct ∧ (Q.work:ℝ) ≤ (2:ℝ)^(w*(x/t)) ∧
    ∀ {U : Type} [AddCommGroup U] {l : List (Digit U)} {h C : ℕ}, 0 < h →
    2^(16*h) ≤ Aspect.side (p*x)*Aspect.side (r*x) →
    0 < lengthBits 0 l → lengthBits 0 l ≤ C*h → Valid l →
    WideRun C h (Aspect.side (p*x)) (Aspect.side (q*x)) (Aspect.side (r*x))
      t Z l Q
      (wideRate C t Z * (2:ℝ)^(w*x))

theorem time_scaled (ht : 0 < t) (Z : ℕ)
    (root : ∃ Q : MM (Aspect.side (p*(x/t))) (Aspect.side (q*(x/t))) (Aspect.side (r*(x/t))),
      Q.Correct ∧ (Q.work:ℝ) ≤ (2:ℝ)^(w*(x/t))) : Timed t Z p q r x w := by
  obtain ⟨Q,v,size⟩ := root
  refine ⟨Q,v,size,?_⟩
  intro U inst l h C hh budget hs fit ok
  apply wide_run hh budget (Aspect.side_pos _) hs fit ok (Aspect.side_pos _)
    (Aspect.side_pos _) (Aspect.side_pos _) (scale_le ht p x) (scale_le ht q x)
    (scale_le ht r x) Q v _ Z
  apply (pow_le_pow_left₀ (by positivity) size t).trans
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (by congr 1; field_simp)

theorem Timed.weaken (h : Timed t Z p q r x w) (hx : 0 ≤ x) (le : w ≤ y) :
    Timed t Z p q r x y := by
  obtain ⟨Q,good,size,test⟩ := h
  refine ⟨Q,good,size.trans (rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right le (by positivity))),?_⟩
  intro U inst l h₀ C hh budget hs fit ok eq u
  obtain ⟨hit,ports,bytes,words,run⟩ := test hh budget hs fit ok eq
  refine ⟨hit,ports,bytes,words,fun W hw => ?_⟩
  obtain ⟨chip,small,bound,time,correct⟩ := run W hw
  have grow : (wideRate C t Z:ℝ) * (2:ℝ)^(w*x) ≤ (wideRate C t Z:ℝ) * (2:ℝ)^(y*x) :=
    mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right le hx)) (by positivity)
  exact ⟨chip,small,fun z hz => (bound z hz).trans grow,
    fun k G i q d a b c => (time k G i q d a b c).trans grow,correct⟩

end
end ThinMatmul.WordRAM
