import TiltRates

/-!
The downward-rounded count is either a mode or one below it. When
the probability is at most 1/2, the latter case loses at most a factor
two. Changing the reference probability then costs the exact KL term
and at most three more bits from the fractional part of the count.
-/

set_option autoImplicit false

namespace ThinMatmul.TiltBinomial
open Real
noncomputable section

variable {s j k : ℕ} {x y : ℝ}

def weight (s : ℕ) (x : ℝ) (j : ℕ) :=
  x^j * (1-x)^(s-j) * (s.choose j:ℝ)

theorem positive (h : j ≤ s) (hx : 0 < x) (hx' : x < 1) :
    0 < weight s x j := by
  have c := Nat.choose_pos h
  have m := sub_pos.mpr hx'
  unfold weight
  positivity

theorem unit (s : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (s+1), weight s x j = 1 := by
  simpa only [show x+(1-x) = 1 by ring,one_pow,weight] using (add_pow x (1-x) s).symm

theorem upper (h : j ≤ s) (hx : 0 < x) (hx' : x < 1) :
    weight s x j ≤ 1 := by
  rw [← unit s x]
  apply Finset.single_le_sum _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  intro i hi
  exact (positive (Nat.le_of_lt_succ <| Finset.mem_range.mp hi) hx hx').le

private theorem recurrence (h : j < s) (x : ℝ) :
    weight s x (j+1) * (((j:ℝ)+1)*(1-x)) = weight s x j * (((s:ℝ)-j)*x) := by
  have h' : ((s-j:ℕ):ℝ) = (s:ℝ)-j := Nat.cast_sub h.le
  have c : (s.choose (j+1):ℝ) * ((j:ℝ)+1) = (s.choose j:ℝ) * ((s:ℝ)-j) := by
    rw [← h']
    exact_mod_cast Nat.choose_succ_right_eq s j
  have p : (1-x)^(s-j) = (1-x)^(s-(j+1))*(1-x) := by
    rw [← pow_succ, show s-(j+1)+1 = s-j by omega]
  rw [weight,weight,pow_succ,p]
  calc
    _ = (s.choose (j+1):ℝ) * ((j:ℝ)+1) * (x^j * x * (1-x)^(s-(j+1)) * (1-x)) := by ring
    _ = _ := by rw [c]; ring

theorem below (hk : k ≤ s) (hx : 0 < x) (hx' : x ≤ 1/2)
    (lo : (k:ℝ) ≤ s*x) (hi : (s:ℝ)*x < k+1) (hj : j ≤ s) :
    weight s x j ≤ 2 * weight s x k := by
  have xy : x < 1 := by linarith
  have pos (i : ℕ) : 0 < ((i:ℝ)+1)*(1-x) := mul_pos (by positivity) (sub_pos.mpr xy)
  have base : weight s x k ≤ 2 * weight s x k := by linarith [positive hk hx xy]
  rcases le_total j k with left|right
  · clear hj
    induction left using Nat.decreasingInduction with
    | self => exact base
    | of_succ i h ih =>
      refine le_trans ?_ ih
      apply (mul_le_mul_iff_left₀ (pos i)).mp
      rw [recurrence (by omega : i < s)]
      have a : (i:ℝ)+1 ≤ k := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left (by linarith) (positive (by omega : i ≤ s) hx xy).le
  · induction j, right using Nat.le_induction with
    | base => exact base
    | succ i h ih =>
      have a := (positive (by omega : i ≤ s) hx xy).le
      rcases h.eq_or_lt with rfl | lt
      · apply (mul_le_mul_iff_left₀ (pos _)).mp
        rw [recurrence (by omega),mul_assoc 2 (weight s x k),mul_left_comm 2 (weight s x k)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]) a
      · refine le_trans ?_ (ih (by omega))
        apply (mul_le_mul_iff_left₀ (pos i)).mp
        rw [recurrence (by omega : i < s)]
        have g : (k:ℝ)+1 ≤ i := by exact_mod_cast lt
        exact mul_le_mul_of_nonneg_left (by linarith) a

theorem lower (hk : k ≤ s) (hx : 0 < x) (hx' : x ≤ 1/2)
    (lo : (k:ℝ) ≤ s*x) (hi : (s:ℝ)*x < k+1) :
    1 ≤ ((s:ℝ)+1) * (2*weight s x k) := by
  nth_rw 1 [← unit s x]
  refine (Finset.sum_le_sum (fun i hi' =>
    below hk hx hx' lo hi (Nat.le_of_lt_succ (Finset.mem_range.mp hi')))).trans ?_
  simp


theorem change_reference (hk : k ≤ s) (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) :
    log (weight s x k) - log (weight s y k) =
      s * SharpGains.kl x y +
      ((s:ℝ)*x-k) * (log (y/x) + log ((1-x)/(1-y))) := by
  have h := Nat.choose_pos hk
  have px := sub_pos.mpr hx'
  have py := sub_pos.mpr hy'
  unfold weight SharpGains.kl
  repeat rw [log_mul (by positivity) (by positivity)]
  rw [log_div px.ne' py.ne', log_div hx.ne' hy.ne', log_div hy.ne' hx.ne']
  simp only [log_pow,Nat.cast_sub hk]
  ring

theorem likelihood (hk : k ≤ s) (hx : 0 < x) (hx' : x ≤ 1/2)
    (hy : 0 < y) (hy' : y ≤ 1/2) (relative : y ≤ 4*x)
    (lo : (k:ℝ) ≤ s*x) (hi : (s:ℝ)*x < k+1) :
    0 ≤ -log (weight s y k) ∧
    -log (weight s y k) ≤ s * SharpGains.kl x y + log ((s:ℝ)+1) + 4*log 2 := by
  have xx : x < 1 := by linarith
  have yy : y < 1 := by linarith
  have px := sub_pos.mpr xx
  have py := sub_pos.mpr yy
  have l := change_reference hk hx xx hy yy
  have a : log (y/x) ≤ 2*log 2 := by
    have e : y/x ≤ (2:ℝ)^2 := (div_le_iff₀ hx).mpr (by linarith)
    simpa [log_pow] using log_le_log (by positivity) e
  have b : log ((1-x)/(1-y)) ≤ log 2 :=
    log_le_log (by positivity) ((div_le_iff₀ py).mpr (by linarith))
  have e : ((s:ℝ)*x-k) * (log (y/x) + log ((1-x)/(1-y))) ≤ 3*log 2 :=
    (mul_le_mul_of_nonneg_left (show log (y/x) + log ((1-x)/(1-y)) ≤ 3 * log 2
        by linarith) (sub_nonneg.mpr lo)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  have m := positive hk hx xx
  have g := log_nonneg (lower hk hx hx' lo hi)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) m.ne'] at g
  exact ⟨neg_nonneg.mpr (log_nonpos (positive hk hy yy).le (upper hk hy yy)),by linarith⟩

end
end ThinMatmul.TiltBinomial
