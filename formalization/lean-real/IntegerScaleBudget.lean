import IntegerScaleGap
import RamGapBase

/-! Exact-area costs for the supplied dimensions. Taking logs of powers
of the two sides lets the factor multiplying the leading term stay one. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Real Cascade Straight
noncomputable section
variable {a b W d f k w : ℕ} {R K ε g x : ℝ}

def Program (W d f k : ℕ) (R K : ℝ) :=
  let ε := trueGap W f k
  ∃ P : MM d f k, P.Correct ∧ (P.work:ℝ) ≤ W*(2:ℝ)^(R*penalty ε) ∧
    (P.products:ℝ) ≤ W*(1+(2:ℝ)^(R*penalty ε)*(2:ℝ)^(-(ε^3/K)*radius W))

theorem comparison (he : 0 < ε) (hu : ε ≤ 1) (hg : 0 < g) (gu : g ≤ 1)
    (v : ε ≤ 2*g) : penalty g ≤ 24*penalty ε := by
  have q : 2/g ≤ 2/(ε/4) := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (by linarith)
  have l : 1 ≤ 2/g := (le_div_iff₀ hg).mpr (by linarith)
  apply le_trans _ (WordRAM.Gap.factor he hu).2.2
  unfold penalty
  exact mul_le_mul (mul_le_mul q (Real.sqrt_le_sqrt q) (by positivity) (by positivity))
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) q)
    (Real.logb_nonneg (by norm_num) l) (by positivity)

theorem program (a₀ : Accuracy W d f a b) (hk : 0 < k) (h : 0 < trueGap W f k)
    (ew : w = digits W k+1) (ok : distant a b w) (wp : 0 < W)
    (kp : 1 ≤ K) (rp : 1 ≤ R)
    (built : Below (ratio a b) (radius W) (loss a b w) K (R*penalty (loss a b w))) :
    Program W d f k (24*R) (8*K) := by
  obtain ⟨m,v,c⟩ := far a₀ hk h ew ok
  obtain ⟨P,good,bill⟩ := built
  obtain ⟨Q,valid,prod,work⟩ := Bilinear.crop good a₀.row a₀.col c
  have eu := (unit_gap a₀ hk h).1
  have gp := (loss_pos m).2.1
  have gu := (loss_pos m).2.2.1.trans (by unfold κ; nlinarith [sq_nonneg (ratio a b-1/2)] :
    κ (ratio a b) ≤ 1)
  have cmp := comparison h eu gp gu v
  have x : 0 ≤ radius W := div_nonneg (bits_nonneg wp) (by norm_num)
  have z : trueGap W f k^3/(8*K) ≤ loss a b w^3/K := by
    have a := pow_le_pow_left₀ h.le v 3
    have p : 0 < K := by linarith
    rw [div_le_div_iff₀ (by positivity) p]
    linarith only [mul_le_mul_of_nonneg_right a p.le]
  have cost := enlarge bill (show 0 ≤ (2:ℝ)^(24*R*penalty (trueGap W f k)) by positivity)
    (by positivity) (rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_left cmp (zero_le_one.trans rp)]))
    (show (2:ℝ)^(-(loss a b w^3/K)*radius W) ≤
      2^(-(trueGap W f k^3/(8*K))*radius W) from
      rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (neg_le_neg z) x))
  refine ⟨Q,valid,?_,?_⟩
  · rw [←area wp]
    exact (Nat.cast_le.mpr work).trans cost.work
  · rw [prod,←area wp]
    exact cost.products

theorem direct (a₀ : Accuracy W d f a b) (hk : 0 < k) (h : 0 < trueGap W f k)
    (hw : W = d*f) (kp : 1 ≤ K) (cheap : 1+2*radius W ≤ R*penalty (trueGap W f k)) :
    Program W d f k R K := by
  obtain ⟨P,ok,pc,cost⟩ := Straight.direct d f k
  obtain ⟨hu,_,_,small⟩ := unit_gap a₀ hk h
  have wp : 0 < W := by
    by_contra! he
    have t := a₀.large
    rw [show W=0 by omega,bits,Nat.cast_zero,Real.logb_zero] at t
    linarith
  have x : 0 ≤ radius W := div_nonneg (bits_nonneg wp) (by norm_num)
  have upper : (k:ℝ) ≤ (2:ℝ)^radius W :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp small
  have z := (div_le_self (pow_nonneg h.le 3) kp).trans (pow_le_one₀ h.le hu)
  rw [show d*k*f=W*k by rw [hw]; ac_rfl] at cost pc
  refine ⟨P,ok,?_,?_⟩
  · have g : (P.work:ℝ) ≤ 2*(W*k:ℝ) := by exact_mod_cast cost
    apply g.trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [show 2*(2:ℝ)^radius W = 2^((1:ℝ)+radius W) by rw [Real.rpow_add (by norm_num),Real.rpow_one]]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · rw [pc,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine upper.trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
    rw [←Real.rpow_add (by norm_num)]
    exact rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [cheap,mul_le_mul_of_nonneg_right z x])

end
end ThinMatmul.IntegerScale
