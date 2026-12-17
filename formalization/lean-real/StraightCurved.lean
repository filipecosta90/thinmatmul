import StraightDepth

namespace ThinMatmul.Aspect
namespace Scale
open Real Filter
open Population (ell r mesh_size)
open BlockVariance (sigma)
noncomputable section
variable {n d : ℕ} {x K : ℝ}
open Shape
open MultiState (Leg)

structure Curved (s : Size) : Prop where
  large : 2 ≤ s.b
  padded : threshold s.a s.b ≤ s.c
  broad : s.x^(4/5:ℝ)*(logb 2 s.x)^(1/5:ℝ) ≤ 3*s.b

namespace Curved
variable {s : Size}

theorem least (h : Curved s) : s.b/2 ≤ s.c := by
  have hb : 0 < s.b := by linarith [h.large]
  refine le_trans ?_ h.padded
  unfold threshold
  rw [le_div_iff₀ (by linarith [s.ba] : 0 < s.a+s.b)]
  nlinarith [s.ba]

theorem pos (h : Curved s) : 0 < s.c := by linarith [h.least,h.large]

theorem gain_eq (h : Curved s) (i : Leg) :
    gain s.a s.b s.c i = target s.a s.b s.c i/s.x := by
  rw [Size.x,exponent,ite_eq_right h.pos.ne']
  exact gain_target h.pos s.ba s.cb h.padded i

theorem gain_size (h : Curved s) (m : Choice s.x n) (i : Leg) :
    1/(18*√(n:ℝ)) ≤ gain s.a s.b s.c i := by
  let v := target s.a s.b s.c i
  have low : s.b/2 ≤ v := by
    unfold v
    cases i <;> simp only [target] <;> linarith [s.ba,h.large,h.least]
  have hv : 0 < v := by linarith [h.large]
  have hp : 0 < (n:ℝ) := by linarith [(mass m.big m.le).1]
  have xp : 0 < s.x := by linarith [m.two]
  have log := log_ge m.two
  have lg : 0 ≤ logb 2 s.x := by linarith
  have e : s.x^4 * logb 2 s.x ≤ (6*v)^5 := by
    have p := pow_le_pow_left₀ (mul_nonneg (rpow_nonneg xp.le _) (rpow_nonneg lg _))
      (h.broad.trans (show 3*s.b ≤ 6*v by linarith)) 5
    rw [mul_pow,← Real.rpow_mul_natCast xp.le,← Real.rpow_mul_natCast lg] at p
    norm_num at p
    exact p
  rw [h.gain_eq,div_le_div_iff₀ (by positivity) xp,one_mul]
  change s.x ≤ v*(18*√(n:ℝ))
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,show (√(n:ℝ))^10 = (n:ℝ)^5 by
    rw [show 10=2*5 by decide,pow_mul,Real.sq_sqrt hp.le]]
  have a := mul_le_mul_of_nonneg_left m.next_mass (by positivity : 0 ≤ s.x^8)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2)
    (by positivity : 0 ≤ (n:ℝ)^5)
  linarith only [a,b,show 0 ≤ (n:ℝ)^5*v^10 by positivity]

end Curved

variable {s : Size} {A : ℝ}

structure Independent (s : Size) (K A : ℝ) (n d : ℕ) where
  copies : ℕ
  size : Leg → ℕ
  circuit : Straight.Sim copies (size .y) (size .z) (size .x)
  valid : circuit.SimCorrect
  count : (2:ℝ)^(outer K n d - A*d) ≤ copies
  low : ∀ i, (2:ℝ)^(2*n*d*gain s.a s.b s.c i-A*d) ≤ size i
  high : ∀ i, (size i:ℝ) ≤ 2^(2*n*d*gain s.a s.b s.c i+A*d)
  cost : (circuit.work:ℝ) ≤ 2^(2*n*d+outer K n d+A*d)

end
end Scale
end ThinMatmul.Aspect
