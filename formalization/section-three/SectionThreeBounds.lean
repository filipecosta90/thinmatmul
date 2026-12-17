import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical bounds for the polynomial construction of Lemma 3.2. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ThinMatmul.SectionThree
open Real Filter
noncomputable section
variable {b m R d k q : ℕ} {ε η L : ℝ}

/-- A path through each triangular matrix may end at any of q+1
boundaries. The exponential part leaves one ε of the target slack. -/
theorem summands (hb : 2 ≤ b) (he : ε ≤ 1) (hm : m = b^2)
    (hr : (R:ℝ) ≤ (1+ε)*m) (large : 8 ≤ (b:ℝ)^ε) (hk : (k:ℝ) ≤ ε*d) :
    ((R^d * m^k * ((q+1) * (2^d * m^(3*k)))^2 : ℕ) : ℝ) ≤
      ((q:ℝ)+1)^2 * (b:ℝ)^((2+15*ε)*d) := by
  have one : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have pos := zero_lt_one.trans_le one
  have r := hr.trans (mul_le_mul_of_nonneg_right (show 1+ε ≤ 2 by linarith) (Nat.cast_nonneg m))
  have first : (8:ℝ)^d ≤ (b:ℝ)^(ε*d) := by
    rw [Real.rpow_mul_natCast pos.le]
    exact pow_le_pow_left₀ (by norm_num) large _
  have side : (m:ℝ)^d = (b:ℝ)^((2:ℝ)*d) := by
    rw [Real.rpow_mul_natCast pos.le,Real.rpow_two,hm,Nat.cast_pow]
  have changes : ((m:ℝ)^k)^7 ≤ (b:ℝ)^(14*ε*d) := by
    rw [hm,Nat.cast_pow,← pow_mul,← pow_mul,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one
    push_cast
    linarith
  push_cast
  calc
    _ ≤ (2*(m:ℝ))^d * m^k * ((q+1) * (2^d * (m:ℝ)^(3*k)))^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) r d) (by positivity)) (by positivity)
    _ = ((q:ℝ)+1)^2 * ((8:ℝ)^d * m^d * ((m:ℝ)^k)^7) := by
      rw [mul_pow, Nat.mul_comm 3 k,pow_mul,show (8:ℝ) = 2^3 by norm_num,
        ← pow_mul (2:ℝ) 3, Nat.mul_comm 3 d,pow_mul]
      ring
    _ ≤ ((q:ℝ)+1)^2 * ((b:ℝ)^(ε*d) * (b:ℝ)^((2:ℝ)*d) * (b:ℝ)^(14*ε*d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul first side.le (by positivity) (by positivity)) changes
        (by positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by rw [← Real.rpow_add pos,← Real.rpow_add pos];congr 2;ring

/-- Exponential slack absorbs any fixed polynomial overhead. -/
theorem absorb_poly (C : ℝ) (p : ℕ) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ d : ℕ in atTop, C * (d:ℝ)^p ≤ r^d := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt p hr).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one] with d h
  change C * ((d:ℝ)^p / r^d) ≤ 1 at h
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos (zero_lt_one.trans hr) d), one_mul] at h
  exact h

theorem absorb_shifted {C : ℝ} (hc : 0 ≤ C) (p : ℕ) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ d : ℕ in atTop, C * ((d:ℝ)+1)^p ≤ r^d := by
  filter_upwards [absorb_poly (C*2^p) p hr, eventually_ge_atTop 1] with d h hd
  have one : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [mul_assoc, ← mul_pow] at h
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : (d:ℝ)+1 ≤ 2*d) p) hc) h

/-- The cost including coefficient extraction and traversing q groups. -/
theorem absorb (hb : 2 ≤ b) (lo : 0 < η) (hi : η < 1/2)
    (he : ε = η/16) (hm : m = b^2) (hr : (R:ℝ) ≤ (1+ε)*m)
    (large : 8 ≤ (b:ℝ)^ε) (q p : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, ∀ L : ℝ, (b:ℝ)^d ≤ L → ∀ k : ℕ, k = ⌊ε*d⌋₊ →
      C * ((d:ℝ)+1)^p * ((R^d * m^k * ((q+1) * (2^d * m^(3*k)))^2 : ℕ) : ℝ) ≤
        (m:ℝ)^d * L^η := by
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have growth : 1 < (b:ℝ)^ε := by linarith
  filter_upwards [absorb_shifted (C:=C*((q:ℝ)+1)^2) (by positivity) p growth] with d bound
  intro L hL k hk
  have ek : (k:ℝ) ≤ ε*d := by rw [hk,he]; exact Nat.floor_le (by positivity)
  have side : (m:ℝ)^d = (b:ℝ)^((2:ℝ)*d) := by
    rw [Real.rpow_mul_natCast bp.le,Real.rpow_two,hm,Nat.cast_pow]
  calc
    _ ≤ C * ((d:ℝ)+1)^p * (((q:ℝ)+1)^2 * (b:ℝ)^((2+15*ε)*d)) :=
      mul_le_mul_of_nonneg_left (summands hb (by linarith) hm hr large ek) (by positivity)
    _ = (C*((q:ℝ)+1)^2*((d:ℝ)+1)^p) * (b:ℝ)^((2+15*ε)*d) := by ring
    _ ≤ ((b:ℝ)^ε)^d * (b:ℝ)^((2+15*ε)*d) := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = (m:ℝ)^d * ((b:ℝ)^d)^η := by
      rw [← Real.rpow_mul_natCast bp.le, ← Real.rpow_add bp, side,
        ← Real.rpow_natCast_mul bp.le, ← Real.rpow_add bp, he]
      congr 1
      ring
    _ ≤ (m:ℝ)^d * L^η :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hL lo.le) (by positivity)

/-- A fixed number of groups of floor(εd) digits covers all digits for large d. -/
theorem bounded_groups (he : 0 < ε) :
    ∃ q : ℕ, ∀ᶠ d : ℕ in atTop, d ≤ q * ⌊ε*(d:ℝ)⌋₊ := by
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / ε)
  refine ⟨q, ?_⟩
  filter_upwards [eventually_ge_atTop q] with d hd
  have hdq : (q:ℝ) ≤ d := by exact_mod_cast hd
  have hed : 2 ≤ ε*d := by
    rw [mul_comm]; exact ((div_lt_iff₀ he).mp (hq.trans_le hdq)).le
  have hf : ε*d/2 ≤ (⌊ε*(d:ℝ)⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (ε*d)]
  have hqe := (div_lt_iff₀ he).mp hq
  have bound : (d:ℝ) ≤ (q:ℝ) * (⌊ε*(d:ℝ)⌋₊:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg q))
    linarith [mul_le_mul_of_nonneg_right hqe.le (Nat.cast_nonneg d)]
  exact_mod_cast bound

/-- Passing from the largest available power of b to the requested width. -/
theorem width_bound (hb : 2 ≤ b) (lo : 0 < η) (hi : η < 1/2)
    (he : ε = η/16) (hk : (b:ℝ)^((1:ℝ)/2-ε) ≤ k) :
    ∀ᶠ d : ℕ in atTop, ∀ L : ℝ, 1 ≤ L → L < (b:ℝ)^(d+1) →
      L^((1:ℝ)/2-η) ≤ (k:ℝ)^d := by
  have one : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ep : 0 < η-ε := by linarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (1 / (η-ε)))] with d dh
  have dg := (div_le_iff₀ ep).mp dh
  intro L low high
  refine le_trans (Real.rpow_le_rpow (by linarith) high.le (show 0 ≤ (1:ℝ)/2-η by linarith)) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hk d)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg b), ← Real.rpow_mul_natCast (Nat.cast_nonneg b)]
  apply Real.rpow_le_rpow_of_exponent_le one
  push_cast
  linarith

/-- Even after adding a padding key and storing each coefficient separately,
the saved rows cost at most a fixed inverse power of the external scale L. -/
theorem savings (hb : 2 ≤ b) (hm : m = b^2) {ρ a : ℝ} (hp : 0 < ρ)
    (hs : ρ < 1) (ha : 0 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∀ L : ℝ, 1 ≤ L → L < (b:ℝ)^(d+1) →
      a*((d:ℝ)+1)*(m:ℝ)^d*ρ^d + 1 ≤ (m:ℝ)^d * L^(-c) := by
  let r := max ρ (1/2)
  have hr : ρ ≤ r := le_max_left _ _
  have half : 1/2 ≤ r := le_max_right _ _
  have rp : 0 < r := hp.trans_le hr
  have rs : r < 1 := max_lt hs (by norm_num)
  let α := -Real.log r / 2
  have ap : 0 < α := by unfold α; linarith [Real.log_neg rp rs]
  have bp : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have bl := Real.log_pos bp
  let c := α / (2 * Real.log b)
  have cp : 0 < c := by unfold c; positivity
  have cl : Real.log b * c = α / 2 := by
    unfold c
    rw [← mul_div_assoc, mul_comm 2, mul_div_mul_left _ _ bl.ne']
  have mm : 2 ≤ (m:ℝ) := by rw [hm, Nat.cast_pow]; nlinarith [show (2:ℝ) ≤ b by exact_mod_cast hb]
  have mr : 1 ≤ (m:ℝ) * r := by nlinarith
  refine ⟨c, cp, ?_⟩
  filter_upwards [absorb_shifted (C:=a+1) (by positivity) 1 (Real.one_lt_exp_iff.mpr ap),
    eventually_ge_atTop 1] with d poly hd
  have one : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [pow_one] at poly
  intro L low high
  have lp : 0 < L := zero_lt_one.trans_le low
  have lc : L^c ≤ (Real.exp α)^d := by
    refine (Real.rpow_le_rpow lp.le high.le cp.le).trans ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg b),
      Real.rpow_def_of_pos (zero_lt_one.trans bp), ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    rw [mul_left_comm, cl]
    linarith [mul_le_mul_of_nonneg_right one ap.le]
  have eg : (Real.exp α)^d * r^d ≤ L^(-c) := by
    rw [Real.rpow_neg lp.le, ← one_div, le_div_iff₀ (by positivity : 0 < L^c)]
    refine (mul_le_mul_of_nonneg_left lc (by positivity)).trans ?_
    rw [← mul_pow, ← mul_pow, show Real.exp α * r * Real.exp α = 1 by
      conv => lhs; arg 1; arg 2; rw [← Real.exp_log rp]
      rw [← Real.exp_add, ← Real.exp_add, show α + Real.log r + α = 0 by unfold α; ring,
        Real.exp_zero], one_pow]
  have pad : 1 ≤ (m:ℝ)^d * r^d := by
    rw [← mul_pow]
    exact one_le_pow₀ mr
  calc
    _ ≤ a*((d:ℝ)+1)*(m:ℝ)^d*r^d + (m:ℝ)^d * r^d :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hr d) (by positivity)) pad
    _ = (m:ℝ)^d * ((a*((d:ℝ)+1)+1)*r^d) := by ring
    _ ≤ (m:ℝ)^d * ((Real.exp α)^d * r^d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left eg (by positivity)
end
end ThinMatmul.SectionThree
