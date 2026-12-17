import RefreshSolid

/-! Demand a cut every time a new mark begins, including in the
first slot. This makes the price of a word multiplicative. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}

def fee (k a : ℕ) : ℝ :=
  (1/(k:ℝ))^a * (1-1/(k:ℝ))^((k-1)*a)

theorem cutRate (hk : 2 ≤ k) : 0 < 1/(k:ℝ) ∧ 1/(k:ℝ) ≤ 1/2 := by
  have p : 0 < k := by omega
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)⟩

theorem fee_pos (hk : 2 ≤ k) (a : ℕ) : 0 < fee k a := by
  obtain ⟨p,q⟩ := cutRate hk
  have e : 0 < 1-1/(k:ℝ) := by linarith
  unfold fee
  positivity

theorem append_fee (k a b : ℕ) : fee k (a+b) = fee k a*fee k b := by
  unfold fee
  rw [mul_add (k-1),pow_add,pow_add]
  ring

theorem row_price (hk : 2 ≤ k) (ha : a ≤ k) :
    1 ≤ (4*(k:ℝ)^3)*((rows (k*a) a).card*fee k a) := by
  have kl : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < k := by omega
  cases a with
  | zero =>
    simp [rows,fee]
    nlinarith [show (1:ℝ) ≤ (k:ℝ)^3 by exact one_le_pow₀ (by linarith)]
  | succ a =>
    obtain ⟨p,q⟩ := cutRate hk
    have h : a+1 ≤ k*(a+1) := by nlinarith
    have e : (↑(k*(a+1):ℕ):ℝ)*(1/k) = ↑(a+1:ℕ) := by push_cast;field_simp
    have b := TiltBinomial.lower h p q e.ge (by rw [e];linarith)
    have eq : TiltBinomial.weight (k*(a+1)) (1/k) (a+1) =
        (k:ℝ)*((rows (k*(a+1)) (a+1)).card*fee k (a+1)) := by
      rw [TiltBinomial.weight,← end_cut kp,Nat.cast_mul,fee,Nat.sub_mul,one_mul]
      ring
    rw [eq] at b
    have v : (↑(k*(a+1):ℕ):ℝ) ≤ (k:ℝ)^2 := by
      exact_mod_cast (show k*(a+1) ≤ k^2 by rw [sq];gcongr)
    have g : ((↑(k*(a+1):ℕ):ℝ)+1)*2*k ≤ 4*(k:ℝ)^3 := by
      have e₁ : (1:ℝ) ≤ (k:ℝ)^2 := by nlinarith
      have e₂ := mul_le_mul_of_nonneg_right e₁ (Nat.cast_nonneg (α:=ℝ) k)
      nlinarith [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg k)]
    apply b.trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right g (mul_nonneg (Nat.cast_nonneg _) (fee_pos hk _).le)

end
end ThinMatmul.Border.Refresh
