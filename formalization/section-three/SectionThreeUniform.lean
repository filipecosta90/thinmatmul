import SectionThreeDegree
import SectionThreeSeed

/-! Lemma 3.1, with the degree chosen before the field. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
  let x (b : ℕ) := 2*logb 2 (b:ℝ)
  let d (b : ℕ) := Grow.One.panel (x b)
  let k (b : ℕ) := ⌊Fine.pow (x b/4-2*d b)⌋₊
  let r (b : ℕ) := ⌊(1+384/x b)*(b:ℝ)^2⌋₊
  let e (b : ℕ) := 1/2-logb (b:ℝ) (k b:ℝ)
  let t (b : ℕ) := (r b:ℝ)/(b:ℝ)^2-1
  have size : Tendsto x atTop atTop := by
    have logs : Tendsto (fun b : ℕ => logb 2 (b:ℝ)) atTop atTop :=
      (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
    exact logs.const_mul_atTop (by norm_num)
  have bounds (a : ℝ) (ha : 0 < a) : ∀ᶠ b : ℕ in atTop,
      (0 ≤ e b ∧ e b ≤ a) ∧ (0 ≤ t b ∧ t b ≤ a) ∧ k b ≤ b ∧
      (k b:ℝ) = (b:ℝ)^(1/2-e b) ∧ (r b:ℝ) = (1+t b)*(b:ℝ)^2 := by
    let z := min a (1/4)
    have hz : 0 < z := lt_min ha (by norm_num)
    filter_upwards [eventually_gt_atTop 1,
      size.eventually (Grow.One.panel_small (show 0 < z/8 by positivity)),
      size.eventually (eventually_ge_atTop (4/z)),
      size.eventually (eventually_ge_atTop (384/a))] with b hb small wide cheap
    have big : (1:ℝ)<b := by exact_mod_cast hb
    have bp := zero_lt_one.trans big
    have xp := lt_of_lt_of_le (show 0 < 4/z by positivity) wide
    have pow (v : ℝ) : Fine.pow (v*logb 2 (b:ℝ)) = (b:ℝ)^v := by
      unfold Fine.pow
      rw [mul_comm,rpow_mul (by norm_num : (0:ℝ)≤2),rpow_logb (by norm_num) (by norm_num) bp]
    have upper : (k b:ℝ) ≤ (b:ℝ)^(1/2:ℝ) := by
      refine (Nat.floor_le (Fine.pos _).le).trans ?_
      rw [←pow]
      exact Fine.mono (by unfold x;linarith only [Nat.cast_nonneg (α:=ℝ) (d b)])
    have lower : (b:ℝ)^(1/2-z) ≤ k b := by
      have le : (1/2-z)*logb 2 (b:ℝ)+1 ≤ x b/4-2*d b := by
        unfold x at *
        linarith only [small,(div_le_iff₀ hz).mp wide]
      have p := Fine.mono le
      rw [Fine.prod,pow,Fine.pone] at p
      have f : Fine.pow (x b/4-2*d b) < k b + (1:ℝ) := Nat.lt_floor_add_one _
      have zh : z ≤ 1/2 := (min_le_right ..).trans (by norm_num)
      linarith only [p,f,Real.one_le_rpow big.le (sub_nonneg.mpr zh)]
    have kp : (0:ℝ)<k b := lt_of_lt_of_le (by positivity) lower
    have p : (k b:ℝ) = (b:ℝ)^(1/2-e b) := by
      unfold e
      rw [sub_sub_cancel,Real.rpow_logb bp big.ne' kp]
    have rlo : b^2 ≤ r b := Nat.le_floor (by
      push_cast
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
    have high : 384/x b ≤ a :=
      (div_le_iff₀ xp).mpr (by linarith only [(div_le_iff₀ ha).mp cheap])
    have rhi : (r b:ℝ) ≤ (1+a)*(b:ℝ)^2 :=
      (Nat.floor_le (by positivity : 0 ≤ (1+384/x b)*(b:ℝ)^2)).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right high _) (by positivity))
    refine ⟨⟨sub_nonneg.mpr ((logb_le_iff_le_rpow big kp).mpr upper),?_⟩,
      ⟨?_,?_⟩,Nat.cast_le (α:=ℝ) |>.mp
        (upper.trans (Real.rpow_le_self_of_one_le big.le (by norm_num))),p,?_⟩
    · unfold e
      linarith only [(le_logb_iff_rpow_le big kp).mpr lower,show z ≤ a from min_le_left ..]
    · have br : (b:ℝ)^2 ≤ r b := by exact_mod_cast rlo
      exact sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa using br))
    · unfold t
      linarith only [(div_le_iff₀ (show (0:ℝ)<(b:ℝ)^2 by positivity)).mpr rhi]
    · unfold t
      rw [add_sub_cancel,div_mul_cancel₀ _ (by positivity)]
  have limit (f : ℕ → ℝ)
      (le : ∀ a : ℝ, 0 < a → ∀ᶠ b : ℕ in atTop, 0 ≤ f b ∧ f b ≤ a) :
      Tendsto f atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun a ha => ?_
    filter_upwards [le (a/2) (by positivity)] with b h
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h.1]
    exact h.2.trans_lt (half_lt_self ha)
  let supply (b D : ℕ) := ∀ (F : Type u) [Field F], SeedTerms F b (k b) (r b) D
  let D (b : ℕ) := if h : ∃ j, supply b j then h.choose else 0
  refine ⟨e,t,k,r,D,limit e (fun a ha => (bounds a ha).mono fun _ h => h.1),
    limit t (fun a ha => (bounds a ha).mono fun _ h => h.2.1),?_⟩
  filter_upwards [bounds 1 zero_lt_one,paper_seed.{u}] with b h rank
  have avail : ∃ j, supply b j := uniform_seed_degree rank
  refine ⟨h.1.1,h.2.1.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_⟩
  rw [show D b = avail.choose from dite_eq_left avail]
  exact avail.choose_spec

end ThinMatmul.Border
