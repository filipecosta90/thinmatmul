import CascadeTarget

/-! The integer scale below the threshold and a uniform real upper
bound for the overhead. The largest admissible scale is enough. -/
namespace ThinMatmul.Cascade
open Real ShortListScale
open Population (r ell mesh_size)
noncomputable section
variable {ε x A B : ℝ} {n j q : ℕ}

def penalty (ε : ℝ) := (2/ε)*√(2/ε)*logb 2 (2/ε)

def shapeCost (B : ℝ) := B*(2*√B)*(1 + logb 2 B + 1)
def savingDen (B : ℝ) := 2*B^3

theorem penalty_one (he : 0 < ε) (hu : ε ≤ 1) : 1 ≤ penalty ε := by
  have g : 2 ≤ 2/ε := (le_div_iff₀ he).mpr (by linarith)
  have a : 1 ≤ 2/ε := by linarith
  have c : 1 ≤ logb 2 (2/ε) :=
    (le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by simpa using g)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le a (by simpa using Real.sqrt_le_sqrt a)) c

theorem shapeCost_pos (hb : 1 ≤ B) : 0 ≤ shapeCost B := by
  have p := logb_nonneg (by norm_num : (1:ℝ) < 2) hb
  unfold shapeCost
  have bp := zero_le_one.trans hb
  positivity

theorem penalty_bound (hn : 513 ≤ n) (he : 0 < ε) (hu : ε ≤ 1) (hb : 1 ≤ B)
    (size : (n:ℝ) ≤ B/ε) : (Φ n:ℝ) ≤ shapeCost B * penalty ε := by
  let T := 2/ε
  have g : 2 ≤ T := (le_div_iff₀ he).mpr (by linarith)
  have a : 1 ≤ logb 2 T :=
    (le_logb_iff_rpow_le (by norm_num) (by unfold T; positivity)).mpr (by simpa using g)
  have tp : 0 < T := by linarith
  have bp : 0 < B := by linarith
  have z : (n:ℝ) ≤ B*T := by
    unfold T
    rw [← mul_div_assoc]
    exact size.trans (div_le_div_of_nonneg_right (by linarith) he.le)
  have rbound : (r n:ℝ) ≤ 2*√(B*T) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have h : (r n:ℝ)^2 ≤ 4*n := by rw [sq]; exact_mod_cast (mesh_size (by omega : 257 ≤ n)).2.2
    linarith
  have e : ((n-1).log2:ℝ) ≤ logb 2 (B*T) := by
    apply (le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact le_trans (by exact_mod_cast (Nat.log2_self_le (by omega : n-1 ≠ 0)).trans (Nat.sub_le n 1)) z
  rw [logb_mul bp.ne' tp.ne'] at e
  have log : 0 ≤ logb 2 B := logb_nonneg (by norm_num) hb
  have bit : (ell n:ℝ) ≤ (1+logb 2 B+1)*logb 2 T := by
    unfold ell
    push_cast
    linarith [le_mul_of_one_le_right log a]
  rw [Real.sqrt_mul bp.le] at rbound
  unfold Φ BlockVariance.sigma shapeCost penalty
  push_cast
  apply le_trans (mul_le_mul z (mul_le_mul rbound bit (by positivity) (by positivity))
    (by positivity) (by positivity))
  unfold T
  exact le_of_eq (by ring)

theorem savings (he : 0 < ε) (hb : 1 ≤ B) (hx : 0 ≤ x) (hn : 0 < n)
    (size : (n:ℝ) ≤ B/ε) (lo : x/(2*n) ≤ q) :
    (ε^3/savingDen B)*x ≤ (q:ℝ)/(n:ℝ)^2 := by
  have bp : 0 < B := by linarith
  have h : (n:ℝ)*ε ≤ B := (le_div_iff₀ he).mp size
  have c := pow_le_pow_left₀ (by positivity) h 3
  have np : 0 < (n:ℝ) := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right lo (sq_nonneg _))
  unfold savingDen
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right c hx]

theorem selection (_hj : 513 ≤ j) (ha : 1 ≤ A) (he : 0 < ε) (hu : ε ≤ 1)
    (large : 3*(j:ℝ)*Φ j ≤ x) :
    ∃ n ≥ j, 3*(n:ℝ)*Φ n ≤ x ∧ (n:ℝ) ≤ (A+j+1)/ε ∧
      (A ≤ ε*n ∨ ((n:ℝ)+1 ≤ (A+j+1)/ε ∧ x < 3*((n:ℝ)+1)*Φ (n+1))) := by
  classical
  let M := ⌈(A+j)/ε⌉₊
  have enough : (A+j)/ε ≤ M := Nat.le_ceil _
  have upper : (M:ℝ) ≤ (A+j+1)/ε := by
    apply (Nat.ceil_lt_add_one (by have := Nat.cast_nonneg (α:=ℝ) j; positivity : 0 ≤ (A+j)/ε)).le.trans
    rw [add_div (A+j) 1]
    exact add_le_add_right (show 1 ≤ 1/ε from (le_div_iff₀ he).mpr (by linarith)) _
  have base : j ≤ M := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact le_trans ((le_div_iff₀ he).mpr (by
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) j) hu])) enough
  let good (m : ℕ) : Prop := 3*(m:ℝ)*Φ m ≤ x
  let n := Nat.findGreatest good M
  have cap : n ≤ M := Nat.findGreatest_le _
  have low : j ≤ n := Nat.le_findGreatest base (show good j from large)
  refine ⟨n,low,Nat.findGreatest_spec base (show good j from large),
    (Nat.cast_le.mpr cap).trans upper,?_⟩
  rcases eq_or_lt_of_le cap with eq|lt
  · left
    rw [eq,mul_comm]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg j)).trans ((div_le_iff₀ he).mp enough)
  · right
    have bad : ¬good (n+1) := fun h => Nat.not_succ_le_self n (Nat.le_findGreatest lt h)
    unfold good at bad
    rw [Nat.cast_add,Nat.cast_one] at bad
    exact ⟨(by exact_mod_cast (show n+1 ≤ M from lt) : (n:ℝ)+1 ≤ M).trans upper,not_le.mp bad⟩

end
end ThinMatmul.Cascade
