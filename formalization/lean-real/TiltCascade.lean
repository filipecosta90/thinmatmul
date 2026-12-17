import TiltCascadeBase

/-! Asymptotic room for both recursive calls and the third direct
fill, with one threshold depending only on the fixed constants. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real Filter Topology
open ShortListScale (scale Φ)
open Population (ell r)
noncomputable section

variable {C : ℝ} {n : ℕ}

private theorem shrink_phi (hn : 2 ≤ n) :
    (s n:ℝ)^2 ≤ (Φ n:ℝ) := by
  have u : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have p : (0:ℝ) < n := by linarith
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (small_power n) 2).trans ?_
  refine le_trans ?_ (lower hn).2
  rw [← rpow_mul_natCast p.le,sqrt_eq_rpow]
  calc
    _ ≤ (n:ℝ)^(1+1/2:ℝ) := rpow_le_rpow_of_exponent_le u (by norm_num)
    _ = _ := by rw [rpow_add p,rpow_one]

private theorem room_base (hn : 2 ≤ n) :
    (n:ℝ)^2 ≤ (Φ n:ℝ)*scale n := by
  have l := lower hn
  refine le_trans ?_ (mul_le_mul l.2 l.1 (by positivity) (Nat.cast_nonneg _))
  rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg n),sq]

private theorem last_fill (hC : 1 ≤ C) (h : 1 ≤ n) (hn : 1 ≤ s n) (hk : 1 ≤ s (s n))
    (b : (n:ℝ)^(13/20:ℝ) ≤ s n)
    (b' : (s n:ℝ)^(13/20:ℝ) ≤ s (s n))
    (a : C*scale n ≤ (n:ℝ)^(51/100:ℝ))
    (a' : C*scale (s n) ≤ (s n:ℝ)^(51/100:ℝ))
    (a'' : C*scale (s (s n)) ≤ (s (s n):ℝ)^(51/100:ℝ)) :
    (C*scale n)*(C*scale (s n))*(C*scale (s (s n)))/((s n:ℝ)*s (s n)) ≤ 1 := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast h
  have c : 0 < C := by linarith
  have p : (0:ℝ) < n := by positivity
  have q : (0:ℝ) < s n := by positivity
  have u : (0:ℝ) < s (s n) := by positivity
  have w : (n:ℝ)^(51/100:ℝ) ≤ ((s n:ℝ)*s (s n))^(49/100:ℝ) := by
    calc
      _ ≤ (n:ℝ)^((13/20+(13/20)*(13/20))*(49/100):ℝ) :=
        rpow_le_rpow_of_exponent_le one (by norm_num)
      _ = ((n:ℝ)^(13/20:ℝ) * ((n:ℝ)^(13/20:ℝ))^(13/20:ℝ))^(49/100:ℝ) := by
        rw [rpow_mul p.le,rpow_add p,rpow_mul p.le (13/20:ℝ)]
      _ ≤ _ := by
        have v := (rpow_le_rpow (by positivity) b (by norm_num : (0:ℝ) ≤ 13/20)).trans b'
        exact rpow_le_rpow (by positivity) (mul_le_mul b v (by positivity) q.le) (by norm_num)
  rw [div_le_one (by positivity)]
  have g (j : ℕ) : 0 ≤ C*scale j := by unfold scale; positivity
  refine (mul_le_mul (mul_le_mul (a.trans w) a' (g _) (by positivity)) a'' (g _) (by positivity)).trans_eq ?_
  rw [mul_assoc,← mul_rpow q.le u.le,← rpow_add (mul_pos q u)]
  norm_num

private theorem next_bound (hC : 1 ≤ C) (hn : 0 < n) (hs : 0 < s n)
    (enough : 2*C ≤ scale n) (small : C*scale n ≤ (s n:ℝ))
    {q y q' : ℝ} (hq : (Φ n:ℝ) ≤ q) (lower : q*scale n ≤ y)
    (upper : y ≤ C*q*scale n) (lo : y/(2*s n) ≤ q') (hi : q' ≤ y/s n) :
    q' ≤ q ∧ q'/(s n:ℝ)^2 ≥ C*q/(n:ℝ)^2 := by
  have qp := (Nat.cast_nonneg _).trans hq
  have cp : 0 < C := by linarith
  have p : (0:ℝ) < n := by positivity
  have t : (0:ℝ) < s n := by positivity
  constructor
  · refine hi.trans ((div_le_iff₀ t).mpr (upper.trans ?_))
    rw [mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left small qp
  · refine le_trans ?_ (div_le_div_of_nonneg_right lo (sq_nonneg _))
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have g : 2*C*q ≤ y := by linarith only [mul_le_mul_of_nonneg_left enough qp,lower]
    have e := mul_le_mul_of_nonneg_left (cube n) (show 0 ≤ 2*C*q by positivity)
    linarith only [e,mul_le_mul_of_nonneg_right g (sq_nonneg (n:ℝ))]

theorem eventually_scale (hC : 1 ≤ C) : ∀ᶠ n in atTop, Scale C n := by
  have g := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b := scale_upper hC
  filter_upwards [eventually_ge_atTop (2:ℕ),grows.eventually (eventually_ge_atTop 2),
    (grows.comp grows).eventually (eventually_ge_atTop 2),g.eventually (eventually_ge_atTop (2*C)),
    root_lower,grows.eventually root_lower,b,grows.eventually (scale_upper (by linarith : 1 ≤ 3*C)),
    (grows.comp grows).eventually b] with n hn hs hu high r₀ r₁ b₀ b₁ b₂
  have np : 1 ≤ n := by omega
  have sp : 1 ≤ s n := by omega
  have up : 1 ≤ s (s n) := Nat.le_trans (by decide : 1 ≤ 2) hu
  have pc : 0 < C := by linarith
  have one : (1:ℝ) ≤ n := by exact_mod_cast np
  have two : (1:ℝ) ≤ s n := by exact_mod_cast sp
  have enough : 2*C ≤ scale n := by
    apply le_trans _ (lower hn).1
    rw [sqrt_eq_rpow]
    exact high
  have small : C*scale n ≤ (s n:ℝ) :=
    b₀.trans ((rpow_le_rpow_of_exponent_le one (by norm_num : (51/100:ℝ) ≤ 13/20)).trans r₀)
  have nn : 0 ≤ scale (s n) := by unfold scale; positivity
  have s₁ : 3*C*scale (s n) ≤ (s n:ℝ) :=
    b₁.trans ((rpow_le_rpow_of_exponent_le two (by norm_num : (51/100:ℝ) ≤ 1)).trans_eq (rpow_one _))
  have s₂ : C*scale (s n) ≤ (s n:ℝ)^(51/100:ℝ) :=
    le_trans (by linarith only [show 0 ≤ C * scale (s n) by positivity]) b₁
  have axis : (Φ (s n):ℝ) ≤ (s n:ℝ) * scale (s n) := by
    rw [Φ,Nat.cast_mul,scale]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast Population.ell_pos _)) (by positivity)
  have cap : 3*C*Φ (s n) ≤ (s n:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left axis (show 0 ≤ 3*C by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left s₁ (Nat.cast_nonneg (α:=ℝ) (s n))]
  refine ⟨sp,below np,?_,by linarith,small.trans (by exact_mod_cast below np),small,?_,
    fun a b c => next_bound hC np sp enough small a b c,last_fill hC np sp up r₀ r₁ b₀ s₂ b₂⟩
  · refine le_trans ?_ (cap.trans (shrink_phi hn))
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro q y hq hy
    have a : 3*(Φ (s n):ℝ) ≤ (s n:ℝ)^2 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith : 3 ≤ 3*C) (by positivity)) cap
    have h := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (s n))
    have b : 3*(s n:ℝ)*Φ (s n) ≤ (s n:ℝ)^3 := by linarith
    exact (b.trans (cube n)).trans ((room_base hn).trans
      ((mul_le_mul_of_nonneg_right hq (by linarith)).trans hy))

end
end ThinMatmul.Cascade
