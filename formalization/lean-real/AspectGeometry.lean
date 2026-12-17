import Shape

/-! The numerical exponent for sorted binary log dimensions in Appendix J.
The extension to zero is explicit because the reciprocal formula is only
intended for positive arguments. -/
namespace ThinMatmul.Aspect
open Shape
noncomputable section
variable {a b c u v : ℝ}

def exponent (a b c : ℝ) := if c = 0 then a+b else omega a b c

theorem zero (a b : ℝ) : exponent a b 0 = a+b := by simp [exponent]

theorem pad (hb : 0 < b) (ha : b ≤ a) (hc : 0 ≤ c) (le : c ≤ b) :
    let v := max c (threshold a b)
    0 < v ∧ v ≤ b ∧ exponent a b c = curve a b v ∧
    exponent a b c = exponent a b v := by
  have hp := hb.trans_le ha
  obtain ⟨ht,_,lt⟩ := threshold_bounds hp hb
  have pos := ht.trans_le (le_max_right c _)
  refine ⟨pos,max_le le lt.le,?_⟩
  rw [exponent,exponent,ite_eq_right pos.ne']
  rcases hc.eq_or_lt with h|h
  · subst c
    rw [ite_eq_left rfl,max_eq_right ht.le,curve_threshold hp hb,omega_through_threshold hp hb ht.le le_rfl]
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_right h.ne']
    exact ⟨(padding h ha le).2.2.2,(padding h ha le).2.2.1⟩

theorem curve_mono (ha : 0 < a) (hb : 0 < b) (lo : threshold a b ≤ u) (hi : u ≤ v) :
    curve a b u ≤ curve a b v := by
  have hu := (threshold_bounds ha hb).1.trans_le lo
  have hv := hu.trans_le hi
  have ht := (threshold_bounds ha hb).1
  rw [curve_identity ha hb hu,curve_identity ha hb hv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ u*v - threshold a b ^ 2 :=
    sub_nonneg.mpr (by rw [sq]; exact mul_le_mul lo (lo.trans hi) ht.le hu.le)
  have m := mul_nonneg (sub_nonneg.mpr hi) h
  linarith only [mul_nonneg (by positivity : 0 ≤ 4*threshold a b) m]

theorem threshold_mono (hb : 0 < b) (hu : 0 < u) (ha : u ≤ a) :
    threshold u b ≤ threshold a b := by
  have hp := hu.trans_le ha
  rw [threshold,threshold,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg b)]

theorem exponent_mono (hb : 0 < b) (hu : b ≤ u) (ha : u ≤ a)
    (hc : 0 ≤ c) (le : c ≤ b) : exponent u b c ≤ exponent a b c := by
  obtain ⟨_,_,e,_⟩ := pad hb hu hc le
  obtain ⟨hv,_,f,_⟩ := pad hb (hu.trans ha) hc le
  rw [e,f]
  refine (curve_mono (hb.trans_le hu) hb (le_max_right _ _)
    (max_le_max le_rfl (threshold_mono hb (hb.trans_le hu) ha))).trans ?_
  rw [curve_cycle u,curve_cycle a]
  exact curve_mono hb hv ((threshold_bounds hb hv).2.1.le.trans hu) ha

theorem square_tail (ha : 0 < a) (hb : 0 < b) :
    curve a b b = a+b+b^2/(4*a) := by
  unfold curve reciprocalSum
  field_simp
  ring

theorem limits (hb : 0 < b) (ha : b ≤ a) (hc : 0 ≤ c) (le : c ≤ b) :
    a+b ≤ exponent a b c ∧ exponent a b c ≤ a+b+b^2/(4*a) ∧
    exponent a b c ≤ 3*a := by
  obtain ⟨pos,high,eq,_⟩ := pad hb ha hc le
  have hp := hb.trans_le ha
  rw [eq]
  have upper := (curve_mono hp hb (le_max_right _ _) high).trans_eq (square_tail hp hb)
  refine ⟨area_le_curve hp hb pos,upper,upper.trans ?_⟩
  have loss : b^2/(4*a) ≤ a := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

end
end ThinMatmul.Aspect
