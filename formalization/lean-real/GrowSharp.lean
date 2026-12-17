import GrowSharpCost

/-! Uniform rank bounds at logarithmic and physical dimensions.
Only the direct rank bound is used below the sharp threshold's onset. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real
open Fine (size pow left right goal)
universe u

theorem size_log {N : ℝ} (hn : 0 < N) (e : ℝ) : size (e*logb 2 N) = ⌈N^e⌉₊ := by
  unfold size pow
  rw [mul_comm,rpow_mul (by norm_num : (0:ℝ)≤2),rpow_logb (by norm_num) (by norm_num) hn]

theorem volume_log {N : ℝ} (hn : 0 < N) : pow (2*logb 2 N) = N^2 := by
  unfold pow
  rw [mul_comm,rpow_mul (by norm_num : (0:ℝ)≤2),rpow_logb (by norm_num) (by norm_num) hn,rpow_two]

theorem of_sharp (give : ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → Sharp.{u} δ)
    {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ C : ℝ, 0 < C ∧ ∀ p₁ p₂ : ℝ, a ≤ p₁ → p₁ ≤ b → p₁+p₂=2 →
      ∀ N : ℝ, 2 ≤ N → ∀ (K : Type u) [Field K],
        ∃ r : ℕ, Ranked r (multiplication K ⌈N^p₁⌉₊ ⌈N^p₂⌉₊ ⌈N^(p₁*p₂/2)⌉₊) ∧
          (r:ℝ) ≤ (2+C*Rate.h (logb 2 N)^3/√(logb 2 N))*N^2 := by
  let δ := min (1/4) (min (a/4) ((2-b)/4))
  have dp : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have dl : δ ≤ a/4 := (min_le_right ..).trans (min_le_left ..)
  have du : δ ≤ (2-b)/4 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨A,ap,large⟩ := give δ dp (min_le_left ..)
  obtain ⟨X,run⟩ := eventually_atTop.1 large
  let C := max (8*A) (directCost X)
  have cap : 8*A ≤ C := le_max_left ..
  refine ⟨C,by linarith only [ap,cap],?_⟩
  intro p₁ p₂ lo hi total N hn K inst
  have np : 0 < N := by linarith
  have lb : 1 ≤ logb 2 N := Strip.log_two.symm.le.trans
    (logb_le_logb_of_le (by norm_num) (by norm_num) hn)
  have xp := zero_lt_one.trans_le lb
  rw [←size_log np,←size_log np,←size_log np,←volume_log np]
  rcases le_total X (logb 2 N) with large|small
  · obtain ⟨r,h,paid⟩ := run _ large (p₂/2) (by linarith) (by linarith) K
    unfold left right goal at h
    rw [show 2*(1-p₂/2)=p₁ by linarith,show 2*(p₂/2)*(1-p₂/2) = p₁*p₂/2 by
      rw [show p₁=2-p₂ by linarith];ring,show 2*(p₂/2)=p₂ by ring] at h
    exact ⟨r,h,paid.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (drop_ceil xp.le ap cap) _) (Fine.pos _).le)⟩
  · have w : p₁*p₂/2 ≤ 2 := by
      have h := mul_le_mul (show p₁ ≤ 2 by linarith) (show p₂ ≤ 2 by linarith)
        (show 0 ≤ p₂ by linarith) (by norm_num)
      linarith
    exact direct_at K lb small (le_max_right ..) (by linarith) (by linarith) w

theorem square_of_sharp (give : ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → Sharp.{u} δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, k ≤ ⌈√(N:ℝ)⌉₊ →
      ∀ (K : Type u) [Field K], ∃ r : ℕ, Ranked r (multiplication K N N k) ∧
        (r:ℝ) ≤ (2+C*Rate.h (logb 2 N)^3/√(logb 2 N))*(N:ℝ)^2 := by
  obtain ⟨C,p,make⟩ := of_sharp give (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)
  refine ⟨C,p,?_⟩
  intro N hn k fit K inst
  obtain ⟨r,h,paid⟩ := make 1 1 le_rfl le_rfl (by norm_num) N (by exact_mod_cast hn) K
  rw [rpow_one,Nat.ceil_natCast,one_mul,← Real.sqrt_eq_rpow] at h
  exact ⟨r,h.transfer (crop K le_rfl le_rfl fit),paid⟩

end ThinMatmul.Border.Grow
end
