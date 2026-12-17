import GapUniversal
import RamRoot

/-! Exact integral shapes for the small tensor factor.
The matrix with the thin index in the middle uses the transposed program. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


def factorCost (R ε : ℝ) : ℕ := 1 + 3*⌈(2:ℝ)^(R * penalty ε)⌉₊

theorem small_factor (h : Below ρ x ε K (R * penalty ε))
    (ha : side (2*(1-ρ)) x = a) (hc : side (2*ρ) x = c)
    (hab : b ≤ a) (hbc : b ≤ c) (fit : b ≤ columns ρ x ε) :
    area a b c ≤ factorCost R ε*(a*c) ∧
    ∃ Q : MM a b c, Q.Correct ∧ Q.work ≤ factorCost R ε*(a*c) := by
  obtain ⟨P,valid,cost⟩ := h
  have size : vol x ≤ (a:ℝ)*c := by
    rw [← ha,← hc,vol,show 2*x = 2*(1-ρ)*x + 2*ρ*x by ring,rpow_add (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
  have bill : P.work ≤ ⌈(2:ℝ)^(R * penalty ε)⌉₊ * (a*c) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply cost.work.trans
    rw [mul_comm _ ((a:ℝ)*c)]
    exact mul_le_mul size (Nat.le_ceil _) (by positivity) (by positivity)
  have eq : factorCost R ε*(a*c) = a*c + 3*(⌈(2:ℝ)^(R * penalty ε)⌉₊*(a*c)) := by
    rw [factorCost,add_mul,one_mul,mul_assoc]
  rw [eq]
  refine ⟨le_trans ?_ (Nat.le_add_right ..),?_⟩
  · exact max_le (max_le (Nat.mul_le_mul_left a hbc) (Nat.mul_le_mul_right c hab)) le_rfl
  obtain ⟨T,ok,_,w⟩ := Bilinear.crop valid ha.ge hc.ge fit
  classical
  obtain ⟨good,_,bound⟩ := T.reorient_spec ok
  exact ⟨T.reorient,good,bound.trans (Nat.add_le_add (Nat.mul_le_mul_left a hbc)
    (Nat.mul_le_mul (by decide) (w.trans bill)))⟩

def lg (a : ℕ) := logb 2 (a:ℝ)

theorem recover (ha : 0 < a) : (2:ℝ)^lg a = a :=
  Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem lg_le (ha : 0 < a) (hb : 0 < b) : lg a ≤ lg b ↔ a ≤ b := by
  rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2),recover ha,recover hb]
  exact Nat.cast_le

theorem any_factor (h : Below ρ x ε K (R * penalty ε)) (he : 0 < ε) (hx : 0 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (eqA : 2*(1-ρ)*x = lg a) (eqC : 2*ρ*x = lg c) (fit : lg b ≤ (κ ρ-ε)*x) :
    area a b c ≤ factorCost R ε*(a*c) ∧
    ∃ Q : MM a b c, Q.Correct ∧ Q.work ≤ factorCost R ε*(a*c) := by
  have le : lg b ≤ κ ρ*x := fit.trans (mul_le_mul_of_nonneg_right (by linarith) hx)
  apply small_factor h
  · rw [side,eqA,recover ha,Nat.ceil_natCast]
  · rw [side,eqC,recover hc,Nat.ceil_natCast]
  · apply (lg_le hb ha).mp
    rw [← eqA]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg (1-ρ)]) hx)
  · apply (lg_le hb hc).mp
    rw [← eqC]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg ρ]) hx)
  · apply Nat.le_floor
    rw [← recover hb]
    exact rpow_le_rpow_of_exponent_le (by norm_num) fit

end
end ThinMatmul.WordRAM
