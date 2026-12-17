import SectionThreeSeedScale

/-! A single root with ⌊x−4d⌋ intervals fits in ⌈√x⌉ groups of
⌈√x⌉ intervals. The last group may be shorter. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow.One
open Real Filter
open Rate (ell)

theorem parameters : ∀ᶠ x : ℝ in atTop,
    1 ≤ √x ∧ (groupSize x:ℝ) ≤ √x*ell x ∧
    ∃ c : ℝ, 0 < c ∧ Data (√x) c x (intervals x) (panel x) ∧
      Partition x c (intervals x) (groupSize x) (groupSize x) := by
  have fp := (rates dp du).1
  have pu := (rates dp du).2
  have pos : 0 < C := zero_lt_one.trans_le cp
  filter_upwards [eventually_ge_atTop (128:ℝ),eventually_ell 16,
    panel_small (by norm_num : (0:ℝ)<1/32),panel_large 2048 (by norm_num),
    panel_large (16*C) (by positivity),panel_large (16000/Flex.c δ) (by positivity)]
      with x hx hl sm space noise reserve
  let n := intervals x
  let d := panel x
  let j := groupSize x
  let L := (ell x:ℝ)
  have xp : 0 < x := by linarith only [hx]
  have one : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith only [hx])
  have hp := zero_lt_one.trans_le one
  have l1 : 1 ≤ L := by linarith only [hl]
  have l3 : L ≤ L^3 := le_self_pow₀ l1 (by decide)
  have l2 : L^2 ≤ L^3 := pow_le_pow_right₀ l1 (by decide)
  have room : 2048*(√x*L^3) ≤ d := space
  have span : 32*(d:ℝ) ≤ x := by linarith only [sm]
  have low : x-4*d-1 ≤ (n:ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  have cap : (n:ℝ) ≤ x-4*d := Nat.floor_le (by linarith only [span,hx])
  have nu : (n:ℝ) ≤ x := by linarith only [cap,Nat.cast_nonneg (α:=ℝ) d]
  have dn : (d:ℝ) ≤ n := by linarith only [span,low,hx]
  have nh : (2:ℝ) ≤ n := by linarith only [span,low,hx]
  have np : 0 < (n:ℝ) := by linarith only [nh]
  have rad := le_mul_of_one_le_right hp.le (one_le_pow₀ l1 (n:=3))
  have shift := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans l1) 3) one
  have large : √x ≤ d := by linarith only [room,rad,one]
  have big : 4*L ≤ √x := by
    apply le_of_mul_le_mul_left _ hp
    rw [Real.mul_self_sqrt xp.le]
    linarith only [room,span,rad,one,mul_le_mul_of_nonneg_left l3 hp.le]
  have jl : √x ≤ j := Nat.le_ceil _
  have ju : (j:ℝ) ≤ √x+1 := (Nat.ceil_lt_add_one (sqrt_nonneg x)).le
  have jj : (n:ℝ) ≤ (j:ℝ)*j := nu.trans (by
    rw [←Real.mul_self_sqrt xp.le]
    exact mul_self_le_mul_self hp.le jl)
  have cost : (j:ℝ)*j ≤ 2*n := by
    refine (mul_self_le_mul_self (Nat.cast_nonneg _) ju).trans ?_
    linarith only [sq_sqrt xp.le,large,span,hx,low]
  have fee : 4000*((j:ℝ)+j)*L ≤ Flex.c δ*d := by
    have haveFee := reserve
    rw [div_mul_eq_mul_div,div_le_iff₀ fp] at haveFee
    have j2 : (j:ℝ)+j ≤ 4*√x := by linarith only [ju,one]
    have use := mul_le_mul j2 l3 (zero_le_one.trans l1) (by positivity)
    linarith only [use,haveFee]
  let c := Flex.c δ*d/n
  have cpos : 0 < c := div_pos (mul_pos fp (hp.trans_le large)) np
  have paid : c*n = Flex.c δ*d := div_mul_cancel₀ _ np.ne'
  have cu : c ≤ 1 := (div_le_one np).mpr
    ((mul_le_of_le_one_left (Nat.cast_nonneg _) pu).trans dn)
  have dev : 16*C*√((n:ℝ)*L) ≤ d := by
    rw [sqrt_mul np.le]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0≤16*C)) noise
    exact mul_le_mul (sqrt_le_sqrt nu)
      ((show √L ≤ L by nlinarith only [l1,sq_sqrt (zero_le_one.trans l1)]).trans l3)
        (sqrt_nonneg _) hp.le
  have count : (j:ℝ) ≤ √x*L :=
    (show (j:ℝ) ≤ √x*2 by linarith only [ju,one]).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hl]) hp.le)
  have hl' : 16 ≤ ell x := by exact_mod_cast hl
  refine ⟨one,count,c,cpos,⟨hx,hl',span,low,cap,paid.le,?_,?_,?_,dev⟩,
    hx,hl',by exact_mod_cast nh,nu,cu,one.trans jl,big.trans jl,?_,?_,cost,?_⟩
  · linarith only [room,rad,dn,one]
  · linarith only [room,rad,shift,one]
  · linarith only [room,mul_le_mul_of_nonneg_left l2 hp.le]
  · linarith only [ju,large,low,span,hx]
  · exact_mod_cast jj
  · rw [paid]
    exact fee

end ThinMatmul.Border.Grow.One
end
