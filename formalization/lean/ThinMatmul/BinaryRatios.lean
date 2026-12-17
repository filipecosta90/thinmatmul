import ThinMatmul.GainsDivergence

/-! Appendix B.2 for the two actual labels. Splitting the ordinary
block into smaller groups leaves its total contribution unchanged,
even for an exchange bias different from the two reference biases. -/
namespace ThinMatmul.Gains
open Lean.Grind OrderedRing
universe u
variable {K : Type u} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {p t a : K}

def binaryGain (L : Log K) (p a : K) :=
  (1-a)*L.ln (ratio p (p+1) (1-a)) + a*L.ln (ratio p 1 a)

theorem ordinary_all (hp : 2 ≤ p) (a : K) : ordinary p a (p+1) = 1-a := by
  unfold ordinary
  grind

theorem binary_fractions (ht : 0 < t) (half : 2*t ≤ 1) :
    A₀ t = 1/p₁ t ∧ 1-A₀ t = (p₁ t + 1)*(1-t)/p₁ t ∧
    B₀ t = (1-t)/p₂ t ∧ 1-B₀ t = (p₂ t + 1)*(1-t)/p₂ t := by
  obtain ⟨u,v⟩ := parents ht half
  obtain ⟨x,y,h⟩ := fractions ht half
  exact ⟨x,(ordinary_all u _).symm.trans (h _).1,y,(ordinary_all v _).symm.trans (h _).2⟩

theorem binary_table (ht : 0 < t) (half : 2*t ≤ 1) :
    ratio (p₁ t) (p₁ t+1) (1-A₀ t) = 1/(1-t) ∧ ratio (p₁ t) 1 (A₀ t) = 1 ∧
    ratio (p₂ t) (p₂ t+1) (1-B₀ t) = 1/(1-t) ∧ ratio (p₂ t) 1 (B₀ t) = 1/(1-t) := by
  obtain ⟨u,v⟩ := parents ht half
  obtain ⟨h,x,y⟩ := ratio_table ht half
  rw [← ordinary_all u (A₀ t),← ordinary_all v (B₀ t)]
  exact ⟨(h _ (by grind)).1,x,(h _ (by grind)).2,y⟩

theorem binary_eq (L : Log K) (hp : 2 ≤ p) (ha : a < 1) :
    binaryGain L p a = gain L p a := by
  refine (mean_const hp a (L.ln (ratio p (p+1) (1-a)))
    (fun m => L.ln (ratio p m (ordinary p a m))) (L.ln (ratio p 1 a)) ?_).symm
  intro m hm
  apply congrArg L.ln
  have h₁ := mul_pos (show 0 < p by grind) (ordinary_pos hp ha hm)
  have h₂ := mul_pos (show 0 < p by grind) (show 0 < 1-a by grind)
  unfold ratio ordinary at *
  grind

theorem binary_gains (L : Log K) (ht : 0 < t) (half : 2*t ≤ 1) :
    binaryGain L (p₁ t) (A₀ t) = (1-A₀ t)*step L t ∧
    binaryGain L (p₂ t) (B₀ t) = step L t ∧
    0 ≤ binaryGain L (p₁ t) (A₀ t) ∧ 0 ≤ binaryGain L (p₂ t) (B₀ t) := by
  obtain ⟨u,v⟩ := parents ht half
  obtain ⟨_,x,_,y⟩ := probabilities ht half
  rw [binary_eq L u x,binary_eq L v y]
  exact ordinary_gains L ht half

end ThinMatmul.Gains
