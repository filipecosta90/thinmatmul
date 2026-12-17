import CascadeCosts
import TiltFillBase
import StraightPositive

/-! A budget relative to the unrounded rectangle of area 2^(2x).
At a widened outermost step no product saving is required. -/
namespace ThinMatmul.Cascade
open Real BudgetTransfer ShortListScale
noncomputable section
variable {x y ρ A : ℝ} {n q M u v t : ℕ}

def discount (n q M : ℕ) := if M = 0 then savingFactor n q else 1

abbrev Rect (ρ x : ℝ) (k : ℕ) :=
  Straight.MM (side (2*(1-ρ)) x) (side (2*ρ) x) k

structure Cost {k : ℕ} (P : Rect ρ x k) (H S : ℝ) : Prop where
  work : (P.work:ℝ) ≤ vol x * H
  products : (P.products:ℝ) ≤ vol x * (1 + H*S)

theorem enlarge {k : ℕ} {P : Rect ρ x k} {H S J T : ℝ} (h : Cost P H S)
    (p : 0 ≤ J) (s : 0 ≤ S) (u : H ≤ J) (v : S ≤ T) : Cost P J T :=
  have pos : 0 ≤ vol x := by unfold vol; positivity
  ⟨h.work.trans (mul_le_mul_of_nonneg_left u pos),
    h.products.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul u v s p) _) pos)⟩

theorem discount_bound (hn : 0 < n) :
    (2:ℝ)^(-(q:ℝ)) ≤ discount n q M ∧ discount n q M ≤ 1 := by
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e : 0 ≤ (q:ℝ) := by positivity
  unfold discount savingFactor
  split
  · constructor
    · apply rpow_le_rpow_of_exponent_le (by norm_num)
      rw [neg_div,neg_le_neg_iff]
      exact div_le_self e (one_le_pow₀ p)
    · exact rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  · exact ⟨rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith),le_rfl⟩

theorem discount_pos : 0 ≤ discount n q M := by
  unfold discount
  split
  · exact saving_pos
  · exact zero_le_one

theorem width_one (ha : 0 ≤ A) : 1 ≤ wideFactor n q M A := by
  unfold wideFactor
  exact one_le_rpow (by norm_num) (by positivity)

theorem absorb (hq : 1 ≤ Φ n) :
    2199023255552 * (factor 1 (Φ n) * wideFactor n q M A) ≤ wideFactor n q M (A+42) := by
  have large : (1:ℝ) ≤ Φ n := by exact_mod_cast hq
  have price : 2199023255552 = (2:ℝ)^(41:ℝ) := by norm_num
  unfold wideFactor factor
  rw [price,← rpow_add (by norm_num : (0:ℝ)<2),← rpow_add (by norm_num : (0:ℝ)<2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [large,show 0 ≤ (M:ℝ)*q/n by positivity]

def panelExponent (A : ℝ) := 262144*⌈A+1⌉₊

theorem panel_positive (ha : 1 ≤ A) : 1 ≤ panelExponent A :=
  Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (by linarith))

private theorem powreflect {a b j : ℕ} (h : a^j < b^j) : a < b :=
  lt_of_not_ge fun e => (not_le.mpr h) (Nat.pow_le_pow_left e _)

theorem panel_floor {J : ℕ} (jp : 0 < J) (ha : 1 ≤ A) (hn : 0 < n)
    (large : 2^(J*⌈A+1⌉₊*q) ≤ min u v) (step : min u v < (t+1)^J) :
    q ≤ u*v ∧ 0 < u ∧ 0 < v ∧ factor A q ≤ (u:ℝ) ∧ factor A q ≤ (v:ℝ) ∧
      factor A q ≤ (t:ℝ)*discount n q M := by
  have lo : 2^(⌈A+1⌉₊*q) ≤ t := by
    have f : (2^(⌈A+1⌉₊*q))^J < (t+1)^J := by
      rw [← pow_mul,Nat.mul_comm _ J,← Nat.mul_assoc J]
      exact large.trans_lt step
    exact Nat.le_of_lt_succ (powreflect f)
  have h : 2^(⌈A+1⌉₊*q) ≤ min u v := le_trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _
      jp))) large
  have cap : (2:ℝ)^((A+1)*q) ≤ ((2^(⌈A+1⌉₊*q):ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← rpow_natCast,Nat.cast_mul]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right
      (Nat.le_ceil _) (Nat.cast_nonneg _))
  have high : factor A q ≤ ((min u v : ℕ):ℝ) := by
    apply (raise_cost (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) q).trans
    exact cap.trans (by exact_mod_cast h)
  have length : q ≤ min u v := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _
      (Nat.ceil_pos.mpr (by linarith : 0 < A+1))))).trans h
  obtain ⟨p,r⟩ := lt_min_iff.mp ((Nat.two_pow_pos _).trans_le h)
  rw [Nat.cast_min] at high
  refine ⟨((le_min_iff.mp length).1.trans (Nat.le_mul_of_pos_right _ r)),p,r,
    (le_min_iff.mp high).1,(le_min_iff.mp high).2,?_⟩
  have tt := cap.trans (show ((2^(⌈A+1⌉₊*q):ℕ):ℝ) ≤ t by exact_mod_cast lo)
  have sm := (discount_bound (M:=M) (q:=q) hn).1
  have le := mul_le_mul tt sm (by positivity) (Nat.cast_nonneg (α:=ℝ) t)
  apply le_trans _ le
  rw [← rpow_add (by norm_num : (0:ℝ)<2),show (A+1)*(q:ℝ) + -(q:ℝ) = A*q by ring]
  exact le_rfl

theorem batch_bound {R I : ℕ} (hp : 0 < I) {H S : ℝ} (hh : 1 ≤ H) (hs : S ≤ 1)
    (bound : (R:ℝ) ≤ I*(1+H*S)) : (ScanCost.cutoff R I:ℝ) ≤ 3*H := by
  have h : I*ScanCost.cutoff R I ≤ R + I := by
    unfold ScanCost.cutoff
    exact (Nat.mul_div_le _ _).trans (Nat.sub_le ..)
  have f : (I:ℝ)*ScanCost.cutoff R I ≤ R+(I:ℝ) := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < I by positivity)
  apply f.trans
  apply (add_le_add_left bound _).trans
  have := mul_le_mul_of_nonneg_left hs (zero_le_one.trans hh)
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) I),
    mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α:=ℝ) I)]

end
end ThinMatmul.Cascade
