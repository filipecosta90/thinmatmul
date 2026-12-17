import SectionThreeDegree
import SectionThreeSeed

/-! Lemma 3.1, with the degree chosen before the field. -/
namespace ThinMatmul.Border
open Filter
universe u

theorem uniform_border_seed {η ν : ℝ} (lo : 0 < η) (hi : η < 1/2) (extra : 0 < ν) :
    ∀ᶠ b : ℕ in atTop, ∃ k r D : ℕ, (b:ℝ)^(1/2-η) ≤ k ∧
      (k:ℝ) ≤ (b:ℝ)^(1/2:ℝ) ∧ k ≤ b ∧ b^2 ≤ r ∧ (r:ℝ) ≤ (1+ν)*(b:ℝ)^2 ∧
      ∀ (F : Type u) [Field F], SeedTerms F b k r D := by
  filter_upwards [narrow_border_seed.{u} lo hi extra] with b h
  obtain ⟨k,r,low,up,kb,rb,price,rank⟩ := h
  obtain ⟨D,all⟩ := uniform_seed_degree rank
  exact ⟨k,r,D,low,up,kb,rb,price,all⟩

open scoped Topology
open Real

/-- The literal asymptotic form of Lemma 3.1. The two errors and the three
integer parameters are fixed as functions of the base before choosing
the field. -/
theorem uniform_border_seed_limit :
    ∃ (e t : ℕ → ℝ) (k r D : ℕ → ℕ), Tendsto e atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ b : ℕ in atTop, 0 ≤ e b ∧ 0 ≤ t b ∧ k b ≤ b ∧
      (k b : ℝ) = (b:ℝ)^(1/2-e b) ∧ (r b : ℝ) = (1+t b)*(b:ℝ)^2 ∧
      ∀ (F : Type u) [Field F], SeedTerms F b (k b) (r b) (D b) := by
  classical
  let u := fun j : ℕ => 1/((j:ℝ)+3)
  have hu (j : ℕ) : 0 < u j := by unfold u;positivity
  have small (j : ℕ) : u j < 1/2 := by
    unfold u
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have limit : Tendsto u atTop (𝓝 0) := by
    have g : Tendsto (fun j : ℕ => (j:ℝ)+3) atTop atTop := by
      refine tendsto_atTop.2 (fun z => ?_)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z)] with j h
      linarith
    simpa only [u,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp g
  let valid := fun b j k r D : ℕ =>
    (b:ℝ)^(1/2-u j) ≤ k ∧ (k:ℝ) ≤ (b:ℝ)^(1/2:ℝ) ∧ k ≤ b ∧ b^2 ≤ r ∧
    (r:ℝ) ≤ (1+u j)*(b:ℝ)^2 ∧ ∀ (F : Type u) [Field F], SeedTerms F b k r D
  let good := fun b j => ∃ k r D, valid b j k r D
  have step (j : ℕ) : ∀ᶠ b : ℕ in atTop, good b j :=
    uniform_border_seed.{u} (hu j) (small j) (hu j)
  let h := fun b => Nat.findGreatest (good b) b
  have grow : Tendsto h atTop atTop := by
    refine tendsto_atTop.2 (fun j => ?_)
    filter_upwards [eventually_ge_atTop j, step j] with b le ok
    exact Nat.le_findGreatest (P:=good b) le ok
  have pick (b : ℕ) : ∃ k r D, good b (h b) → valid b (h b) k r D := by
    by_cases ok : good b (h b)
    · obtain ⟨k,r,D,hk⟩ := ok
      exact ⟨k,r,D,fun _ => hk⟩
    · exact ⟨0,0,0,fun a => False.elim (ok a)⟩
  choose k r D row using pick
  let e := fun b : ℕ => 1/2-logb (b:ℝ) (k b:ℝ)
  let t := fun b : ℕ => (r b:ℝ)/(b:ℝ)^2-1
  have bounds : ∀ᶠ b : ℕ in atTop, (0 ≤ e b ∧ e b ≤ u (h b)) ∧
      (0 ≤ t b ∧ t b ≤ u (h b)) ∧ k b ≤ b ∧
      (k b:ℝ) = (b:ℝ)^(1/2-e b) ∧ (r b:ℝ) = (1+t b)*(b:ℝ)^2 ∧
      ∀ (F : Type u) [Field F], SeedTerms F b (k b) (r b) (D b) := by
    filter_upwards [step 0, eventually_gt_atTop 1] with b ok hb
    have big : (1:ℝ)<b := by exact_mod_cast hb
    have bp : (0:ℝ)<b := by linarith
    obtain ⟨low,high,kb,base,price,forms⟩ :=
      row b (Nat.findGreatest_spec (P:=good b) (Nat.zero_le _) ok)
    have kp : (0:ℝ)<k b := lt_of_lt_of_le (by positivity) low
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,kb,?_,?_,forms⟩
    · exact sub_nonneg.mpr ((logb_le_iff_le_rpow big kp).mpr high)
    · unfold e
      linarith only [(le_logb_iff_rpow_le big kp).mpr low]
    · have br : (b:ℝ)^2 ≤ r b := by exact_mod_cast base
      exact sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa using br))
    · unfold t
      linarith only [(div_le_iff₀ (show (0:ℝ)<(b:ℝ)^2 by positivity)).mpr price]
    · unfold e
      rw [sub_sub_cancel,Real.rpow_logb bp big.ne' kp]
    · unfold t
      rw [add_sub_cancel,div_mul_cancel₀ _ (by positivity)]
  refine ⟨e,t,k,r,D,?_,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (limit.comp grow)
      (bounds.mono fun _ a => a.1.1) (bounds.mono fun _ a => a.1.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (limit.comp grow)
      (bounds.mono fun _ a => a.2.1.1) (bounds.mono fun _ a => a.2.1.2)
  exact bounds.mono fun _ a => ⟨a.1.1,a.2.1.1,a.2.2⟩

end ThinMatmul.Border
