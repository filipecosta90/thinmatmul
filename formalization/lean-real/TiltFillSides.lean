import TiltFillBase

/-! Rounding each side by at most one outer cell. The two relative
errors combine within the stated single geometric term. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real
noncomputable section

variable {δ ρ x y A p nq : ℝ} {q B Z : ℕ}

private theorem one_round {r t : ℝ} (size : t * 2^((q:ℝ)+2) ≤ r) :
    r + t ≤ r * (1 + (2:ℝ)^(-(q:ℝ))/4) := by
  have h := mul_le_mul_of_nonneg_right size (show 0 ≤ (2:ℝ)^(-(q:ℝ)) by positivity)
  rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),
    show (q:ℝ)+2+ -(q:ℝ)=2 by ring,Real.rpow_two] at h
  linarith

theorem both_round {u v : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v)
    (a : u ≤ (2:ℝ)^(2*(1-ρ)*x)*(1 + (2:ℝ)^(-(q:ℝ))/4))
    (b : v ≤ (2:ℝ)^(2*ρ*x)*(1 + (2:ℝ)^(-(q:ℝ))/4)) :
    u * v ≤ vol x * (1 + (2:ℝ)^(-(q:ℝ))) := by
  have e : (2:ℝ)^(-(q:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have w : (1 + (2:ℝ)^(-(q:ℝ))/4)^2 ≤ 1 + (2:ℝ)^(-(q:ℝ)) := by
    nlinarith [show 0 ≤ (2:ℝ)^(-(q:ℝ)) by positivity]
  refine (mul_le_mul a b vp (up.trans a)).trans ?_
  rw [mul_mul_mul_comm,← sq,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    show 2*(1-ρ)*x + 2*ρ*x = 2*x by ring]
  exact mul_le_mul_of_nonneg_left w (by positivity)

private theorem side_up (size : (q:ℝ)+2 ≤ p*x) :
    (side p x:ℝ) ≤ (2:ℝ)^(p*x)*(1 + (2:ℝ)^(-(q:ℝ))/4) := by
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^(p*x))).le.trans (one_round ?_)
  rw [one_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) size

theorem vol_up (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (size : (q:ℝ)+2 ≤ 2*δ*x) :
    (side (2*(1-ρ)) x:ℝ)*side (2*ρ) x ≤ vol x*(1 + (2:ℝ)^(-(q:ℝ))) := by
  have px : 0 ≤ x := by nlinarith [Nat.cast_nonneg (α:=ℝ) q]
  exact both_round (by positivity) (by positivity)
    (side_up (size.trans (mul_le_mul_of_nonneg_right (by linarith) px)))
    (side_up (size.trans (mul_le_mul_of_nonneg_right (by linarith) px)))

theorem side_fill (hB : 1 ≤ B) (hq : 1 ≤ q) (hz : 0 < Z)
    (py : 0 ≤ p*y)
    (sz : logb 2 (Z:ℝ) ≤ p*nq + A*q)
    (room : (A+B+4)*q ≤ p*(x-y-nq)) :
    ∃ u : ℕ, side p x ≤ side p y * Z * u ∧ 2^(B*q) ≤ u ∧
      (side p y:ℝ)*Z*u ≤ (2:ℝ)^(p*x)*(1 + (2:ℝ)^(-(q:ℝ))/4) := by
  have base : (1:ℝ) < 2 := by norm_num
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have bp : (1:ℝ) ≤ B := by exact_mod_cast hB
  have dy : (side p y:ℝ) ≤ (2:ℝ)^(p*y+1) := by
    rw [side, Real.rpow_add (by norm_num : (0:ℝ) < 2),rpow_one]
    linarith [Real.one_le_rpow base.le py,Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^(p*y))]
  have z : (Z:ℝ) ≤ (2:ℝ)^(p*nq+A*q) :=
    (Real.logb_le_iff_le_rpow base (by positivity)).mp sz
  let W := (side p y:ℝ)*Z
  let T := (2:ℝ)^(p*x)
  have wp : 0 < W := by have := side_pos p y; unfold W; positivity
  have limit : W * (2:ℝ)^((B:ℝ)*q+2) ≤ T := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul dy z (by positivity) (by positivity))
      (by positivity : 0 ≤ (2:ℝ)^((B:ℝ)*q+2))).trans ?_
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le base.le (by linarith)
  let u := ⌈T/W⌉₊
  have high : T ≤ W*u := by
    rw [mul_comm]
    exact (div_le_iff₀ wp).mp (Nat.le_ceil _)
  refine ⟨u,Nat.ceil_le.mpr ?_,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_mul]; exact high
  · have l : (2:ℝ)^((B:ℝ)*q) ≤ T/W := by
      rw [le_div_iff₀ wp,mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le base.le (by linarith)) wp.le) limit
    have g := l.trans (Nat.le_ceil _)
    rw [← Nat.cast_mul, Real.rpow_natCast] at g
    exact_mod_cast g
  · have h : (u:ℝ) ≤ T/W+1 := (Nat.ceil_lt_add_one (div_nonneg (by unfold T; positivity) wp.le)).le
    have e := mul_le_mul_of_nonneg_left h wp.le
    rw [mul_add,mul_one,mul_div_cancel₀ _ wp.ne'] at e
    refine e.trans (one_round ?_)
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le base.le
      (by nlinarith)) wp.le) limit

end
end ThinMatmul.Cascade
