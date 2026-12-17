import SeedDiagonal
import StraightFlatten

/-! A fully uniform epsilon form of the seed lemma. The same
number of terms works over every field, and both errors can be
made arbitrarily small independently. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4800
namespace ThinMatmul.Border
open Real Filter Topology Straight Cascade
noncomputable section
universe u
variable {a b c r : ℕ} {K : Type u} [Field K]

theorem border_seed {η ν : ℝ} (lo : 0 < η) (hi : η < 1/2) (extra : 0 < ν) :
    ∀ᶠ b : ℕ in atTop, ∃ k r : ℕ, (b:ℝ)^(1/2-η) ≤ k ∧
      (k:ℝ) ≤ (b:ℝ)^(1/2:ℝ) ∧ k ≤ b ∧ b^2 ≤ r ∧ (r:ℝ) ≤ (1+ν)*(b:ℝ)^2 ∧
      ∀ (F : Type u) [Field F], ExactTerms r (multiplication F b b k) ∧
        Ranked r (multiplication F b b k) := by
  let β := (1:ℝ)/2-η/2
  let ε := 1/2-β
  obtain ⟨R,H,hr,hh,cost⟩ := Cascade.universal_thin.{0,0,0}
  let C := 4*(2:ℝ)^(R*penalty ε)
  have hp : 0 < ε := by unfold ε β;linarith
  have lim : Tendsto (fun n : ℕ => C * (n:ℝ)^(-(ε^3/H))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by positivity : 0 < ε^3/H)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    rw [mul_zero] at h
    exact h
  have large : Tendsto (fun n : ℕ => (n:ℝ)^(η/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < η/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, large.eventually (eventually_ge_atTop 2),
    lim.eventually (gt_mem_nhds extra)] with b hb grow small
  have big : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have base : 0 < (b:ℝ) := by linarith
  let k := ⌊(b:ℝ)^β⌋₊
  have lower : (b:ℝ)^(1/2-η) ≤ k := by
    have pow : (b:ℝ)^β = (b:ℝ)^(1/2-η)*(b:ℝ)^(η/2) := by
      rw [← Real.rpow_add base]
      congr 1
      unfold β;ring
    have low := Real.one_le_rpow big (show 0 ≤ (1:ℝ)/2-η by linarith)
    have p : (b:ℝ)^β < k + (1:ℝ) := Nat.lt_floor_add_one _
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr grow)]
  have upper : (k:ℝ) ≤ (b:ℝ)^(1/2:ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le big (by unfold β;linarith))
  have le : k ≤ b := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact upper.trans (Real.rpow_le_self_of_one_le big (by norm_num))
  obtain ⟨P,ok,_,_,bound⟩ := cost β (by unfold β;linarith) (by unfold β;linarith) b hb
  have pos : 0 < k := by exact Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) lower)
  obtain ⟨Q,v,eq,_⟩ := Bilinear.transpose ok
  refine ⟨k,P.products,lower,upper,le,by rw [sq];exact output_rank ok pos,?_,?_⟩
  · rw [mul_comm (1+ν)]
    exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add_right small.le _) (by positivity))
  · intro F inst
    have p := exact_terms (decompose F v)
    rw [eq] at p
    exact ⟨p,p.ranked⟩
end
end ThinMatmul.Border
