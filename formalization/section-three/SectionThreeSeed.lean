import SectionThreeSeedGroups

/-! Lemma 3.1. The width and term count depend only on the integer
base b. No field and no tolerance enters the choice of either number. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option exponentiation.threshold 262144
noncomputable section
namespace ThinMatmul.Border.Grow.One
open Filter Real Paired
open Fine (pow right goal)
universe u

theorem one_bound : ∀ᶠ y:ℝ in atTop, ∀ (K : Type u) [Field K],
    Bound K (1/2) y (-(2*panel (2*y))) (1+384/(2*y)) := by
  have grow : Tendsto (fun y:ℝ => 2*y) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [grow.eventually parameters,grow.eventually (narrow_seed.{u} dp le_rfl),
    grow.eventually (seed_slack dp dp 0),
    grow.eventually (eventual_budget (show 0<δ/2 by norm_num [δ]) le_rfl)]
    with y dat panels slack budget
  obtain ⟨hr,bgt,c,hc,p,part⟩ := dat
  let d := panel (2*y)
  have xp : 0<2*y := by linarith [p.xp]
  have large : (1:ℝ)≤d := by linarith only [p.big hr,Fine.big p.hl]
  have cheap : 1/(2*y)≤1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith [p.xp])
  have slack' : pow (-(δ*d)) ≤ 1/(2*y) := by simpa only [zero_sub] using (slack d p.panel).2.2
  have cd : Flex.c δ ≤ δ := by norm_num [Flex.c,δ]
  intro K inst
  obtain ⟨V,r,rank,paid,init,row,col⟩ := Fine.seed (panels d p.panel K) dp
    (show δ≤1/2 by norm_num [δ]) (show (1:ℝ)/2≤1-δ by norm_num [δ])
    (rates dp du).1 cd large (by positivity) slack' cheap
  rw [show 1+384/(2*y)=1+64*(6/(2*y)) by ring]
  unfold Bound
  refine forest_at dp du budget.1 (by convert budget.2.1 using 1;ring) (by gcongr;norm_num)
    ((div_le_iff₀ xp).mpr (by linarith [p.xp])) (by norm_num [δ]) (by norm_num [δ]) le_rfl
    (by norm_num) rank paid (initial_volume row col) (by linarith only [p.small]) ?_
  intro J hJ
  rw [show right (1/2) y = 2*y/2 by unfold right;ring,
    show goal (1/2) y = 2*y/4 by unfold goal;ring, div_one,← sub_eq_add_neg]
  exact p.earn hr hc bgt part init hJ

end ThinMatmul.Border.Grow.One

namespace ThinMatmul.Border
open Filter Real Grow
universe u

/-- A single root gives the exact choices used in Appendix C. -/
theorem paper_seed : ∀ᶠ b : ℕ in atTop,
    let x := 2*logb 2 (b:ℝ)
    let d := ⌈x^(2/3:ℝ)⌉₊
    let k := ⌊Fine.pow (x/4-2*d)⌋₊
    let r := ⌊(1+384/x)*(b:ℝ)^2⌋₊
    ∀ (F : Type u) [Field F], Ranked r (multiplication F b b k) := by
  have logs : Tendsto (fun b : ℕ => logb 2 (b:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,logs.eventually One.one_bound.{u}] with b hb bound
  intro x d k r F inst
  have base := Nat.cast_pos (α:=ℝ) |>.mpr hb
  obtain ⟨R,rank,price⟩ := bound F
  rw [volume_log base] at price
  have eq : Fine.size (logb 2 (b:ℝ)) = b := by simpa using size_log base 1
  rw [show Fine.left (1/2) (logb 2 (b:ℝ)) = logb 2 (b:ℝ) by unfold Fine.left;ring,
    show Fine.right (1/2) (logb 2 (b:ℝ)) = logb 2 (b:ℝ) by unfold Fine.right;ring,eq,
    show Fine.goal (1/2) (logb 2 (b:ℝ)) = x/4 by unfold Fine.goal x;ring,
    ← sub_eq_add_neg] at rank
  exact (rank.transfer (crop F le_rfl le_rfl (Nat.floor_le_ceil _))).mono (Nat.le_floor price)

/-- Read the fixed-tolerance version from the same integer widths
and ranks. This does not choose a new root as the tolerance changes. -/
theorem narrow_border_seed {η ν : ℝ} (lo : 0 < η) (hi : η < 1/2) (extra : 0 < ν) :
    ∀ᶠ b : ℕ in atTop, ∃ k r : ℕ, (b:ℝ)^(1/2-η) ≤ k ∧
      (k:ℝ) ≤ (b:ℝ)^(1/2:ℝ) ∧ k ≤ b ∧ b^2 ≤ r ∧ (r:ℝ) ≤ (1+ν)*(b:ℝ)^2 ∧
      ∀ (F : Type u) [Field F], Ranked r (multiplication F b b k) := by
  have logs : Tendsto (fun b : ℕ => logb 2 (b:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  have bits : Tendsto (fun b : ℕ => 2*logb 2 (b:ℝ)) atTop atTop :=
    logs.const_mul_atTop (by norm_num)
  filter_upwards [paper_seed.{u},eventually_ge_atTop 2,
    bits.eventually (One.panel_small (show 0 < η/8 by positivity)),
    bits.eventually (eventually_ge_atTop (4/η)),
    bits.eventually (eventually_ge_atTop (384/ν))]
    with b rank hb small width price
  let x := 2*logb 2 (b:ℝ)
  let d := One.panel x
  let k := ⌊Fine.pow (x/4-2*d)⌋₊
  let r := ⌊(1+384/x)*(b:ℝ)^2⌋₊
  have big : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have base := zero_lt_one.trans_le big
  have xp : 0 < x := lt_of_lt_of_le (by positivity : 0<4/η) width
  have eq (a : ℝ) : Fine.pow (a*logb 2 (b:ℝ)) = (b:ℝ)^a := by
    unfold Fine.pow
    rw [mul_comm,rpow_mul (by norm_num : (0:ℝ)≤2),rpow_logb (by norm_num) (by norm_num) base]
  have low : (b:ℝ)^(1/2-η) ≤ k := by
    have le : (1/2-η)*logb 2 (b:ℝ)+1 ≤ x/4-2*d := by
      linarith only [small,(div_le_iff₀ lo).mp width]
    have e := Fine.mono le
    rw [Fine.prod,eq,Fine.pone] at e
    have f : Fine.pow (x/4-2*d) < k + (1:ℝ) := Nat.lt_floor_add_one _
    linarith only [e,f,Real.one_le_rpow big (sub_nonneg.mpr hi.le)]
  have upper : (k:ℝ) ≤ (b:ℝ)^(1/2:ℝ) := by
    refine (Nat.floor_le (Fine.pos _).le).trans ?_
    rw [←eq]
    exact Fine.mono (by unfold x;linarith only [Nat.cast_nonneg (α:=ℝ) d])
  have bound : 384/x ≤ ν := (div_le_iff₀ xp).mpr
    (by linarith only [(div_le_iff₀ extra).mp price])
  refine ⟨k,r,low,upper,?_,Nat.le_floor ?_,?_,rank⟩
  · exact Nat.cast_le (α:=ℝ) |>.mp
      (upper.trans (Real.rpow_le_self_of_one_le big (by norm_num)))
  · push_cast
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · exact (Nat.floor_le (by positivity : 0 ≤ (1+384/x)*(b:ℝ)^2)).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right bound _) (by positivity))

end ThinMatmul.Border
end
