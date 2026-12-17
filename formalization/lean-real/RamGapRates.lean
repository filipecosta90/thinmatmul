import RamScriptGap

/-! Uniformity of the rate after tensoring. The constant multiplying
the output-word count in both arithmetic and field clocks grows by at
most D^t when the template width is multiplied by D. -/
namespace ThinMatmul.WordRAM
open Filter Real Cascade
variable {A B : ℝ} {D t : ℕ}

theorem root_rate_gap (pos : 0 < D) (t C Z : ℕ) :
    rootRate t C D Z ≤ rootRate t C 1 Z * D^t := by
  rw [rootRate,rootRate,mul_one,mul_pow]
  conv_rhs => rw [add_mul]
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
  exact le_of_eq (by simp only [mul_assoc])

theorem field_rate_gap (pos : 0 < D) (t C Z : ℕ) :
    Monic.rateField C (factoryRate t C D Z) ≤ Monic.rateField C (factoryRate t C 1 Z)*D^t := by
  rw [Monic.rateField,Monic.rateField,add_mul,factoryRate,factoryRate]
  apply Nat.add_le_add _ (Nat.le_mul_of_pos_right _ (by positivity))
  rw [mul_right_comm (rootRate ..) 4]
  exact Nat.mul_le_mul_right _ (root_rate_gap pos ..)

theorem bounded_rate {R ε : ℝ} (pos : 0 < D)
    (le : (D:ℝ) ≤ (2:ℝ)^(R*penalty ε)) (t C Z : ℕ) :
    (Monic.rateField C (factoryRate t C D Z):ℝ) ≤
      Monic.rateField C (factoryRate t C 1 Z) * (2:ℝ)^((R*t)*penalty ε) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (field_rate_gap pos t C Z)
  rw [Nat.cast_mul,Nat.cast_pow] at h
  apply h.trans
  rw [mul_right_comm R,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le _) (by positivity)

theorem orders_gap (ha : 0 < A) (hb : 0 < B) (sum : A+B=2) (ht : 0 < t) (G : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 →
      ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ (2:ℝ)^(R * penalty (ε/4)) ∧
      ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
      let d := ⌈(N:ℝ)^A⌉₊
      let f := ⌈(N:ℝ)^B⌉₊
      Orders A B (A*B/2-ε) d e f (measured N f) t N D G := by
  let ρ := B/(A+B)
  let δ := min ρ (1-ρ)
  have hd : 0 < δ := by
    have hp : ρ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact lt_min (by unfold ρ;positivity) (by linarith)
  have hs : δ ≤ 1/2 := by unfold δ; linarith [min_le_left ρ (1-ρ),min_le_right ρ (1-ρ)]
  obtain ⟨R,p,all⟩ := covers_gap (show 0 < δ/4 by positivity) (by linarith)
  refine ⟨R,p,?_⟩
  intro ε he small
  have mid : ε ≤ 1 := by nlinarith [sq_nonneg (A-B)]
  obtain ⟨m,Y,supply,bound⟩ := all (ε/4) (by positivity) (by linarith)
  let D := 1+2*m
  let γ := A*B/2-ε
  have hg : 0 ≤ γ := sub_nonneg.mpr small
  have gap : γ < A*B/(A+B) := by rw [sum];exact sub_lt_self _ he
  obtain ⟨_,_,_,_,_,grow⟩ := eventual_measured ha hb hg gap ht
  have size : Tendsto lg atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  refine ⟨D,by unfold D;omega,bound,?_⟩
  filter_upwards [grow,Backend.big_root ha ht (Named.price D G),
    Backend.big_root ha ht ⌈(2:ℝ)^(2*Y)⌉₊,eventually_gt_atTop (1:ℕ),
    size.eventually (eventually_ge_atTop (4*t/(A*B/(A+B)-γ)))] with N current bill length hn maxN
  intro e ep le d f
  obtain ⟨dp,fp,short,fit,w,_⟩ := current e ep le
  have large : 2*Y ≤ lg (root d t) := by
    have peak := (Nat.le_ceil ((2:ℝ)^(2*Y))).trans (Nat.cast_le.mpr length)
    exact (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2)
      ((by positivity : (0:ℝ)<(2:ℝ)^(2*Y)).trans_le peak)).mpr peak
  have H := scaled_shape ha hb hg gap ht hn maxN ep le w.tiny
  dsimp only at H
  rw [show 2*(A*B/(A+B)-γ)/(A+B) = ε by rw [sum];unfold γ;ring] at H
  exact ⟨dp,ep,fp,short,fit,ht,w,bill,fun _ pg gl => quote_root H supply dp ep fp pg gl large⟩

end ThinMatmul.WordRAM
