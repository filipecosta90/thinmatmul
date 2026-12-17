import BorderScore
/-! A success costs at most log₂(2r) in raw multiplicity. All other
readers along a prefix pay zero in this upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Refresh Real
variable {r : ℕ} {P : Policy ℚ} {x y : Fin 3} {l : Script} {p : ℝ}

theorem exchange_pos (i x : Fin 3) (l : Script) (b : List Bool) :
    0 ≤ exchanges i x l b := by
  induction l generalizing x b with
  | nil => simp [exchanges]
  | cons h l ih =>
    rcases h with ⟨p,y⟩
    cases b
    · simp [exchanges]
    rw [exchanges]
    exact add_nonneg (by split <;> norm_num) (ih _ _)

theorem log_rate (hr : 2 ≤ r) : 0 ≤ logb 2 (2*(r:ℝ)) := by
  apply logb_nonneg (by norm_num)
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  linarith

theorem Matches.discount (m : Matches r P x y p) (hr : 2 ≤ r) (b : Bool) (i : Fin 3) :
    -logb 2 (P.factor i b) ≤ logb 2 (2*(r:ℝ)) *
      (if x ≠ y ∧ i ≠ x ∧ i ≠ y ∧ b = true then 1 else 0) := by
  have pos := m.positive
  have small := m.small
  have d : 0 < 1-p := by linarith
  rw [m.factor]
  by_cases e : mark x y i
  · obtain ⟨u,v,z⟩ := e
    rw [ite_eq_left (show mark x y i from ⟨u,v,z⟩)]
    cases b
    · simp only [Bool.false_eq_true,and_false,ite_false,mul_zero,neg_nonpos]
      exact logb_nonneg (by norm_num) ((le_div_iff₀ d).mpr (by linarith))
    rw [ite_eq_left rfl,ite_eq_left ⟨u,v,z,rfl⟩,mul_one]
    rw [← logb_inv]
    have rr : 0 < r := by omega
    apply logb_le_logb_of_le (by norm_num) (by positivity)
    rw [inv_le_iff_one_le_mul₀ (by positivity),← mul_div_assoc,le_div_iff₀ d]
    have q := (div_le_iff₀ (by positivity : 0 < 2*(r:ℝ))).mp m.minimum
    linarith
  have f : ¬(x ≠ y ∧ i ≠ x ∧ i ≠ y ∧ b = true) := by
    rintro ⟨a,c,d,_⟩;exact e ⟨a,c,d⟩
  simp [e,f]

theorem Sync.cost (h : Sync r P x l) (hr : 2 ≤ r) (w : List Bool)
    (live : w ∈ P.paths l.length) (i : Fin 3) (z : List Bool) (hz : z <+: w) :
    -logb 2 (P.ideal i z) ≤ logb 2 (2*(r:ℝ))*exchanges i x l w := by
  induction l generalizing x P w z with
  | nil =>
    simp [Policy.paths] at live
    subst w
    simp at hz
    simp [hz,Policy.ideal,exchanges]
  | cons a l ih =>
    rcases a with ⟨p,y⟩
    cases z with
    | nil =>
      simpa [Policy.ideal] using mul_nonneg (log_rate hr) (exchange_pos i x ((p,y)::l) w)
    | cons b z =>
      obtain ⟨tail,rfl⟩ := hz
      rw [List.cons_append] at live ⊢
      rw [Sync] at h
      obtain ⟨ok,live⟩ := P.split_path l.length b _ live
      have obs : observes x y b = b := by
        unfold observes
        split
        · next e => exact (ok (h.1.clear.mpr e)).symm
        · rfl
      have step := h.2 b
      rw [obs] at step
      have sub := ih step _ live z ⟨tail,rfl⟩
      rw [Policy.ideal,logb_mul (P.factor_pos i b).ne' ((P.child b).ideal_pos i z).ne',
        exchanges,mul_add,neg_add]
      exact add_le_add (h.1.discount hr b i) sub

theorem factor_floor {u v : ℝ} (hp : 0 < u) (h : -logb 2 u ≤ v) :
    1 ≤ (2:ℝ)^v*u := by
  have e := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h
  rw [rpow_neg (by norm_num),rpow_logb (by norm_num) (by norm_num) hp] at e
  simpa [inv_mul_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_right e hp.le

end ThinMatmul.Border.Dyad
