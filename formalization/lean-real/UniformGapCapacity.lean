import FixedGapWidth

/-! Pay both the tape setup threshold and the address allowance
from the same lower bound on the logarithm of the outer length. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ThinMatmul.WordRAM.FixedGap
open Real Cascade
open Gap (Controlled)
variable {A R ε U P : ℝ} {C D G N t : ℕ}

def requiredRoom (t C D : ℕ) : ℕ :=
  Monic.rateField C (factoryRate t C D 1) * C + 96 + 1025

theorem room_price (hR : 1 ≤ R) (t C G : ℕ) :
    Controlled (fun ε => Named.price (upper R ε) G + requiredRoom t C (upper R ε)) := by
  have v := upper_price hR
  have x := v.add (Gap.Controlled.fixed 1)
  have y := Gap.Controlled.fixed G
  have z := y.add (((Gap.Controlled.fixed 32).mul (x.pow 2)).mul
    (y.add ((Gap.Controlled.fixed 2048).mul x)))
  have w := (((((factory hR t C).field C).mul
    (Gap.Controlled.fixed C)).add (Gap.Controlled.fixed 96)).add (Gap.Controlled.fixed 1025))
  exact z.add w

theorem room_bound {P : ℝ} (cost : ∀ ε, 0 < ε → ε ≤ 1 →
    ((Named.price (upper R ε) G + requiredRoom t C (upper R ε) : ℕ) : ℝ) ≤ (2:ℝ)^(P*penalty ε))
    (ep : 0 < ε) (eu : ε ≤ 1) (ds : (D:ℝ) ≤ (2:ℝ)^(R*penalty (ε/4))) :
    ((Named.price D G:ℕ):ℝ) ≤ (2:ℝ)^(P*penalty ε) ∧
    ((requiredRoom t C D:ℕ):ℝ) ≤ (2:ℝ)^(P*penalty ε) := by
  have z : D ≤ upper R ε := Nat.cast_le (α:=ℝ) |>.mp (ds.trans (Nat.le_ceil _))
  have one : Named.price D G ≤ Named.price (upper R ε) G := by
    unfold Named.price;gcongr
  have two : requiredRoom t C D ≤ requiredRoom t C (upper R ε) := by
    have cut := factory_mono ds t C
    unfold requiredRoom Monic.rateField
    gcongr
  have u := cost ε ep eu
  exact ⟨(Nat.cast_le.mpr (one.trans (Nat.le_add_right ..))).trans u,
    (Nat.cast_le.mpr (two.trans (Nat.le_add_left ..))).trans u⟩

theorem log_lower (ha : 0 < A) (hn : 1 < N) (ht : 0 < t) :
    A*lg N/t ≤ lg (root ⌈(N:ℝ)^A⌉₊ t) := by
  obtain ⟨dp,low,_⟩ := lg_ceiling hn ha ht
  refine low.trans ?_
  let d := ⌈(N:ℝ)^A⌉₊
  have r := (root_ok dp ht).1
  have z := (lg_le dp (dp.trans_le r)).mpr r
  rw [lg_pow] at z
  rw [div_le_iff₀ (by positivity : (0:ℝ) < t),mul_comm (lg _)]
  exact z

noncomputable def margin (A U P : ℝ) (t : ℕ) :=
  max 1 (max (Gap.cutoff t) (max P ((2*(96*U)+P)*t/A)))

theorem compare (ha : 0 < A) (hU : 0 ≤ U) (hP : 0 ≤ P) (ht : 0 < t) (hn : 1 < N)
    (ep : 0 < ε) (eu : ε ≤ 1) (h : margin A U P t * penalty ε / ε ≤ lg N) :
    Gap.cutoff t * penalty ε ≤ lg N ∧ P * penalty ε ≤ lg N ∧
    P*penalty ε ≤ lg (root ⌈(N:ℝ)^A⌉₊ t) ∧
    2*(U * penalty (ε/4) / (ε/4)) ≤ lg (root ⌈(N:ℝ)^A⌉₊ t) := by
  let y := penalty ε/ε
  have pp : 0 ≤ penalty ε := zero_le_one.trans (penalty_one ep eu)
  have py : 0 ≤ y := by unfold y; positivity
  have up : penalty ε ≤ y :=
    (le_div_iff₀ ep).mpr (mul_le_of_le_one_right pp eu)
  rw [mul_div_assoc] at h
  have bound {u : ℝ} (small : u ≤ margin A U P t) : u*y ≤ lg N :=
    (mul_le_mul_of_nonneg_right small py).trans h
  have l : Gap.cutoff t*y ≤ lg N := bound ((le_max_left ..).trans (le_max_right ..))
  have m : P*y ≤ lg N := bound
    (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..))
  have big : (2*(96*U)+P)*t/A*y ≤ lg N :=
    bound (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..))
  have top : (2*(96*U)+P)*y ≤ lg (root ⌈(N:ℝ)^A⌉₊ t) := by
    apply le_trans _ (log_lower ha hn ht)
    rw [div_mul_eq_mul_div,div_le_iff₀ ha] at big
    rw [le_div_iff₀ (by positivity : (0:ℝ)<t)]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using big
  have shift := (Gap.factor ep eu).2.2
  have dy : U * penalty (ε/4)/(ε/4) ≤ 96*U*y := by
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left shift hU) (by positivity)) (by unfold y;exact le_of_eq (by ring))
  refine ⟨(mul_le_mul_of_nonneg_left up (by unfold Gap.cutoff;positivity)).trans l,
    (mul_le_mul_of_nonneg_left up hP).trans m,?_,?_⟩
  · exact ((mul_le_mul_of_nonneg_left up hP).trans
      (mul_le_mul_of_nonneg_right (by linarith : P ≤ 2*(96*U)+P) py)).trans top
  · exact (mul_le_mul_of_nonneg_left dy (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right (by linarith) py).trans top)

end ThinMatmul.WordRAM.FixedGap
