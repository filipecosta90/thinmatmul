import BoundaryScale

/-! Three progressively smaller filler scales. Using a floor at the
two-thirds power lets the comparison of the two quadratic savings use
the exact inequality s³ ≤ n². -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real Filter Topology
open ShortListScale (scale Φ)
open Population (ell r)
noncomputable section

def s (n : ℕ) := ⌊(n:ℝ)^(2/3:ℝ)⌋₊

theorem grows : Tendsto s atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop)

variable {C : ℝ} {n : ℕ}

structure Scale (C : ℝ) (n : ℕ) : Prop where
  pos : 0 < s n
  small : s n ≤ n
  shrink : C*(Φ (s n):ℝ) ≤ Φ n
  weight : C ≤ scale n
  small_scale : C*scale n ≤ (n:ℝ)
  small_scale' : C*scale n ≤ (s n:ℝ)
  room : ∀ {q y : ℝ}, (Φ n:ℝ) ≤ q → q*scale n ≤ y → 3*(s n:ℝ)*Φ (s n) ≤ y
  next : ∀ {q y q' : ℝ}, (Φ n:ℝ) ≤ q → q*scale n ≤ y → y ≤ C*q*scale n →
    y/(2*s n) ≤ q' → q' ≤ y/s n → q' ≤ q ∧ q'/(s n:ℝ)^2 ≥ C*q/(n:ℝ)^2
  tail : (C*scale n)*(C*scale (s n))*(C*scale (s (s n)))/((s n:ℝ)*s (s n)) ≤ 1

theorem small_power (n : ℕ) : (s n:ℝ) ≤ (n:ℝ)^(2/3:ℝ) :=
  Nat.floor_le (by positivity)

theorem cube (n : ℕ) : (s n:ℝ)^3 ≤ (n:ℝ)^2 := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (small_power n) 3).trans_eq ?_
  rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

theorem below (hn : 0 < n) : s n ≤ n := by
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : (s n:ℝ) ≤ n := (small_power n).trans
    ((rpow_le_rpow_of_exponent_le p (by norm_num : (2/3:ℝ) ≤ 1)).trans_eq (rpow_one _))
  exact_mod_cast h

theorem lower (hn : 2 ≤ n) :
    √(n:ℝ) ≤ scale n ∧ (n:ℝ)*√(n:ℝ) ≤ Φ n := by
  have l : (1:ℝ) ≤ ell n := by exact_mod_cast Population.ell_pos n
  have h : (n:ℝ) ≤ (r n:ℝ)^2 := by exact_mod_cast (Dyadic.level_bounds hn).1
  have e := (sqrt_le_iff.mpr ⟨Nat.cast_nonneg (r n),h⟩)
  have f : √(n:ℝ) ≤ (BlockVariance.sigma n:ℝ) := by
    rw [BlockVariance.sigma,Nat.cast_mul]
    exact e.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) l)
  exact ⟨f.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) l),
    (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg n)).trans_eq (Nat.cast_mul _ _).symm⟩

theorem scale_upper (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C*scale n ≤ (n:ℝ)^(51/100:ℝ) := by
  have small := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/100)).const_mul_left
    (8*C/(log 2)^2)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually small,
    eventually_ge_atTop 513] with n cost hn
  have pc : 0 < C := by linarith
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ps := sqrt_pos_of_pos pn
  have e : 8*C*(logb 2 n)^2 ≤ (n:ℝ)^(1/100:ℝ) := by
    simp only [Real.norm_eq_abs,Real.rpow_two,one_mul] at cost
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at cost
    unfold Real.logb
    ring_nf at cost ⊢
    exact cost
  have a := SharpBoundary.scale_bound hn
  unfold GroupedWidth.overhead at a
  have f : scale n ≤ 8*(logb 2 n)^2*√(n:ℝ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ pn ps] at a
    apply (mul_le_mul_iff_left₀ ps).mp
    rw [mul_assoc _ (√(n:ℝ)),Real.mul_self_sqrt pn.le]
    exact a
  rw [show (51/100:ℝ) = 1/100+1/2 by norm_num,rpow_add pn,← sqrt_eq_rpow]
  linarith only [mul_le_mul_of_nonneg_left f pc.le,mul_le_mul_of_nonneg_right e ps.le]

theorem root_lower : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(13/20:ℝ) ≤ s n := by
  have g := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/60)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [g.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with n h hn
  change (2:ℝ) ≤ (n:ℝ)^(1/60:ℝ) at h
  have pn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have a : 1 ≤ (n:ℝ)^(13/20:ℝ) := Real.one_le_rpow pn (by norm_num)
  have b := mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)^(13/20:ℝ) by positivity)
  rw [← rpow_add pos,show (13/20:ℝ)+1/60 = 2/3 by norm_num] at b
  unfold s
  linarith only [a,b,Nat.lt_floor_add_one ((n:ℝ)^(2/3:ℝ))]

end
end ThinMatmul.Cascade
