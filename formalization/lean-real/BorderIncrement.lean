import BorderWave

/-! Explicit logarithmic increment for a rounded dot. The score
excludes the H-to-L exchange so it adds along successive groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ThinMatmul.Border
open Real
variable {F H s : ℕ} {S : Series s} {w : List Bool} {V W L Z : Box} {ε δ : ℝ}

theorem binary_floor : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [log_inv] at h
  linarith

theorem lower_log (pos : 0 ≤ ε) (cap : ε ≤ 1/2) :
    -(2*ε) ≤ log (1-ε) := by
  have hp : 0 < 1-ε := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have e : (1-ε)⁻¹ ≤ 2*ε+1 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  linarith

private theorem log_shape {x y : ℝ} (px : 0 < x) (py : 0 < y)
    (pos : 0 ≤ ε) (cap : ε ≤ 1/2)
    (lo : (1-ε)^3*x ≤ (1+ε)*y) (hi : (1-ε)*y ≤ x) :
    |logb 2 y - logb 2 x| ≤ 14*ε := by
  have p : 0 < 1-ε := by linarith
  have q : 0 < 1+ε := by linarith
  have l := log_le_log (by positivity) lo
  have u := log_le_log (by positivity) hi
  rw [log_mul (by positivity) px.ne',log_pow,log_mul q.ne' py.ne'] at l
  rw [log_mul p.ne' py.ne'] at u
  push_cast at l
  have r := lower_log pos cap
  have t := log_le_sub_one_of_pos q
  have lim := mul_le_mul_of_nonneg_left binary_floor pos
  unfold logb
  rw [← sub_div,abs_div,abs_of_pos (show 0 < log 2 by linarith [binary_floor]),
    div_le_iff₀ (by linarith [binary_floor])]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

namespace Series

def score (S : Series s) (w : List Bool) (i : Fin 3) :=
  logb 2 (S.growth i w) - logb 2 (S.tree.mass i w)

theorem growth_pos (S : Series s) (w : List Bool) (i : Fin 3) : 0 < S.growth i w :=
  (S.policy ℚ).ideal_pos i w

theorem Rounded.increment (h : S.Rounded V W L w Z ε δ) (small : ε ≤ 1/2)
    (cost : ∀ i, 0 < L i) (funds : ∀ i, 0 < V i) (i : Fin 3) :
    |logb 2 (Z i) - logb 2 (V i) - S.score w i - (logb 2 (L i)-logb 2 (W i))| ≤ 14*ε := by
  have p : (0:ℝ) < V i := by exact_mod_cast funds i
  have l : (0:ℝ) < L i := by exact_mod_cast cost i
  have a := S.growth_pos w i
  have wpos := pos_of_mul_pos_left (h.mass i) (S.tree.unit i w).1
  have b := pos_of_mul_pos_right (h.mass i) (Nat.cast_nonneg _)
  have y := h.side i
  have sub := sub_pos.mpr h.small
  have q := lt_of_lt_of_le (by positivity) y.1
  have z := pos_of_mul_pos_right q (by have := h.loss;positivity)
  have lo : (1-ε)^3*((L i:ℝ)*V i*S.growth i w) ≤
      (1+ε)*((W i:ℝ)*S.tree.mass i w*Z i) := by simpa only [mul_assoc] using y.1
  have hi : (1-ε)*((W i:ℝ)*S.tree.mass i w*Z i) ≤
      (L i:ℝ)*V i*S.growth i w := by simpa only [mul_assoc] using y.2
  have k := log_shape (by positivity) (by positivity) h.loss small lo hi
  rw [logb_mul (by positivity) z.ne',logb_mul wpos.ne' b.ne',
      logb_mul (by positivity) a.ne',logb_mul l.ne' p.ne'] at k
  unfold score
  exact le_trans (le_of_eq (congrArg abs (by ring))) k

end Series

namespace Grid

def debit (F : ℕ) (i : Fin 3) := if i = 0 then -logb 2 F else logb 2 F

theorem debit_eq (large : 4 ≤ F) (bound : F ≤ H) (divide : F ∣ H) (i : Fin 3) :
    logb 2 (span F H i) - logb 2 H = debit F i := by
  have a : 0 < F := by omega
  have b : 0 < H := by omega
  unfold debit
  by_cases e : i = 0
  · rw [ite_eq_left e]
    have pos := span_pos large bound i
    have id : F*span F H i = H := by simp [span,e,Nat.mul_div_cancel' divide]
    have f := congrArg (fun x : ℕ => logb 2 x) id
    rw [Nat.cast_mul,logb_mul (by positivity) (by positivity)] at f
    linarith
  simp [span,e,logb_mul (by positivity : (F:ℝ) ≠ 0) (by positivity : (H:ℝ) ≠ 0)]
end Grid
end ThinMatmul.Border
