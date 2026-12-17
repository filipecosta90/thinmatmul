import FullTransfer

/-! Lemma I.1 for every n ≥ 2. On the bounded initial range we use
one column. Rounding the two outer sides costs a vanishing relative
error even there, since the aspect parameter stays away from 0 and 1. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.Cascade
open Real ShortListScale BudgetTransfer
noncomputable section
variable {ρ δ x A C : ℝ} {n : ℕ}

private theorem rounded_side {p : ℝ} (hp : δ ≤ p) (hx : 0 ≤ x) :
    (side p x:ℝ) ≤ (2:ℝ)^(p*x) * (1+(2:ℝ)^(-(δ*x))) := by
  have h : (1:ℝ) ≤ (2:ℝ)^(p*x) * (2:ℝ)^(-(δ*x)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.one_le_rpow (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hp hx]
  rw [mul_add,mul_one]
  exact (Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^(p*x) by positivity)).le.trans
    (add_le_add_right h _)

private theorem rounded_area (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ) (hx : 0 ≤ x) :
    (side (2*(1-ρ)) x:ℝ)*side (2*ρ) x ≤ vol x*(1+3*(2:ℝ)^(-(δ*x))) := by
  have u := rounded_side (p:=2*(1-ρ)) (by linarith : δ ≤ _) hx
  have v := rounded_side (p:=2*ρ) (by linarith : δ ≤ _) hx
  refine (mul_le_mul u v (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← sq,← Real.rpow_add (by norm_num : (0:ℝ)<2),
    show 2*(1-ρ)*x + 2*ρ*x = 2*x by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : (2:ℝ)^(-(δ*x)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  nlinarith [show 0 ≤ (2:ℝ)^(-(δ*x)) by positivity]

private theorem bounded_scale (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ) (hx : 0 ≤ x)
    (hn : 2 ≤ n) (hc : 6 ≤ C) (ha : (n:ℝ) ≤ A) :
    ∃ P : Rect ρ x 1, P.Correct ∧
      Cost P (factor C (Φ n)) ((2:ℝ)^(-(δ*x/(n:ℝ)^3))) ∧
      κ ρ*x - A*x/n ≤ logb 2 (1:ℝ) := by
  obtain ⟨P,ok,prod,work⟩ := Straight.vector (side (2*(1-ρ)) x) (side (2*ρ) x)
  have m : 1 ≤ Φ n :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.two_pow_pos _) (Population.ell_pos n))
  have b : 40 ≤ factor C (Φ n) := by
    have r : 6 ≤ C*(Φ n:ℝ) := hc.trans (le_mul_of_one_le_right
      (by linarith : 0 ≤ C) (by exact_mod_cast m))
    exact (by norm_num : (40:ℝ) ≤ 2^(6:ℝ)).trans
      (rpow_le_rpow_of_exponent_le (by norm_num) r)
  have u := rounded_area hd lo hi hx
  have y : 0 ≤ vol x := by unfold vol; positivity
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨P,ok,⟨?_,?_⟩,?_⟩
  · have w := Nat.cast_le (α:=ℝ) |>.mpr work
    push_cast at w
    refine w.trans ((mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 10)).trans ?_)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ y
    have g : (2:ℝ)^(-(δ*x)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
    linarith
  · rw [prod,Nat.cast_mul]
    apply u.trans
    apply mul_le_mul_of_nonneg_left _ y
    apply add_le_add_right
    apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact neg_le_neg (div_le_self (by positivity) (one_le_pow₀ np))
  · rw [logb_one,sub_nonpos]
    have k : κ ρ ≤ 1 := by unfold κ; nlinarith [sq_nonneg (ρ-1/2)]
    refine (mul_le_of_le_one_left hx k).trans ?_
    rw [le_div_iff₀ (by linarith : (0:ℝ)<n),mul_comm]
    exact mul_le_mul_of_nonneg_right ha hx

/-- Each admissible scale gives one signed circuit attaining both
bounds. The constants are uniform on the closed aspect interval. -/
theorem combining_copies (hd : 0 < δ) (hh : δ ≤ 1/2) :
    ∃ A C c : ℝ, 0 < A ∧ 0 < C ∧ 0 < c ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
    ∃ k : ℕ, 0 < k ∧ ∃ P : Rect ρ x k, P.Correct ∧
      (P.work:ℝ) ≤ vol x*(2:ℝ)^(C*Φ n) ∧
      (P.products:ℝ) ≤ vol x*(1+(2:ℝ)^(C*Φ n - c*x/(n:ℝ)^3)) ∧
      κ ρ*x - A*x/n ≤ logb 2 (k:ℝ) := by
  obtain ⟨A,D,ha,_,N,make⟩ := three_step_circuit hd hh (le_refl 184921)
  let B := max A (N:ℝ)
  let C := max A 6
  have ab : A ≤ B := le_max_left ..
  have ac : A ≤ C := le_max_left ..
  have big : 6 ≤ C := le_max_right ..
  refine ⟨B,C,δ,by linarith,by linarith,hd,?_⟩
  intro n hn ρ x lo hi size
  have hx : 0 ≤ x := le_trans (by positivity) size
  suffices ∃ k : ℕ, 0 < k ∧ ∃ P : Rect ρ x k, P.Correct ∧
      Cost P (factor C (Φ n)) ((2:ℝ)^(-(δ*x/(n:ℝ)^3))) ∧
      κ ρ*x - B*x/n ≤ logb 2 (k:ℝ) by
    obtain ⟨k,kp,P,ok,cost,width⟩ := this
    refine ⟨k,kp,P,ok,cost.work,?_,width⟩
    rw [sub_eq_add_neg (C*Φ n), Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact cost.products
  by_cases ge : N ≤ n
  · obtain ⟨_,lower,upper,f⟩ := make n ge ρ x lo hi size
    obtain ⟨k,kp,P,ok,cost,width⟩ := f 0 (by simp)
    let q := SharpBoundary.quotient ((184921:ℕ):ℝ) D n x
    rw [wide_zero,discount,ite_eq_left rfl] at cost
    have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have save : δ*x/(n:ℝ)^3 ≤ (q:ℝ)/(n:ℝ)^2 := by
      have e := (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp lower
      rw [pow_succ,← div_div,div_right_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ np]
      linarith only [e,mul_le_mul_of_nonneg_right hh hx]
    refine ⟨k,kp,P,ok,enlarge cost nonneg saving_pos (raise_cost ac _) ?_,?_⟩
    · apply rpow_le_rpow_of_exponent_le (by norm_num)
      rw [neg_div]
      exact neg_le_neg save
    · simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at width
      apply le_trans _ width
      apply sub_le_sub_left
      rw [mul_div_assoc]
      exact mul_le_mul ab upper (by positivity) (by linarith)
  · have b : (n:ℝ) ≤ B := (Nat.cast_le.mpr (by omega : n ≤ N)).trans (le_max_right ..)
    refine ⟨1,by decide,?_⟩
    rw [Nat.cast_one]
    exact bounded_scale hd lo hi hx hn big b

end
end ThinMatmul.Cascade

