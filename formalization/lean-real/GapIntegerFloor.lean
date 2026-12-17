import GapIntegerRank

/-! The quotient in the guard retains at least half of the scale.
Using the absolute correction handles an arbitrary signed offset. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ThinMatmul.WordRAM.ThinRank
open Real Cascade Filter ShortListScale
variable {n A q m : ℕ} {x ε B : ℝ}

theorem quotient_floor (L : ℕ) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 3*(n:ℝ)*Φ n ≤ x →
      x/(2*n) ≤ SharpBoundary.quotient L D n x := by
  have ev := GroupedWidth.overhead_zero.const_mul (((L:ℝ)+|D|)*8)
  have near := ev.eventually (gt_mem_nhds (show ((L:ℝ)+|D|)*8*0 < 1/4 by norm_num))
  obtain ⟨b,hb⟩ := exists_nat_gt |D|
  filter_upwards [near,eventually_ge_atTop b,eventually_ge_atTop 513] with n h large hn
  intro x hx
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have y : |D| < n := hb.trans_le (by exact_mod_cast large)
  have s := scale_one hn
  have p : 0 ≤ (L:ℝ)*scale n := mul_nonneg (by positivity) (by linarith)
  have a := mul_le_mul_of_nonneg_left (SharpBoundary.scale_bound hn)
    (by positivity : 0 ≤ (L:ℝ)+|D|)
  have upper : (L+|D|)*(scale n/n) ≤ 1/4 := a.trans (by linarith)
  rw [← mul_div_assoc,div_le_iff₀ np] at upper
  have cap : (n:ℝ)+L*scale n+|D| ≤ 5*(n:ℝ)/4 := by nlinarith [abs_nonneg D]
  have base : (n:ℝ) ≤ n+L*scale n+|D| := by linarith [abs_nonneg D]
  have lo := (floor_bounds hn base cap hx _ rfl).2.1
  refine lo.trans (Nat.cast_le.mpr (Nat.floor_mono ?_))
  exact div_le_div_of_nonneg_left (le_trans (by positivity) hx)
    (by linarith [neg_le_abs D]) (by linarith [le_abs_self D])

theorem discount (hn : 0 < n) (half : lg A = 2*x)
    (low : x/(2*n) ≤ q) :
    BudgetTransfer.savingFactor n q ≤ decay n A := by
  unfold BudgetTransfer.savingFactor decay
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [neg_div,neg_le_neg_iff,half]
  refine le_trans ?_ (div_le_div_of_nonneg_right low (sq_nonneg _))
  exact le_of_eq (by field_simp;ring)

theorem decay_bound (hn : 0 < n) (half : lg A = 2*x)
    (he : 0 < ε) (hb : 1 ≤ B) (hx : 0 ≤ x) (small : (n:ℝ) ≤ B/ε) :
    decay n A ≤ (2:ℝ)^(-(ε^3/savingDen B * x)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [neg_le_neg_iff,half]
  have y : (n:ℝ)*ε ≤ B := (le_div_iff₀ he).mp small
  have yp := pow_le_pow_left₀ (by positivity) y 3
  have bp : 0 < B := by linarith
  unfold savingDen
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right yp hx]

end ThinMatmul.WordRAM.ThinRank
