import IntegerScaleGeometry
import IntegerScaleLayout

/-! A reusable certificate for any one of the three levels. The next
call takes the actual integral list's copy count as its area. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Cascade ShortListScale BudgetTransfer Real Filter
noncomputable section
variable {W a b n q M B L D : ℕ} {x y δ A C K : ℝ} {F : Formula}

structure Step (a b W L D n M : ℕ) (A C K x y : ℝ) (F : Formula) : Prop where
  small : F.I ≤ W
  scale : Cascade.Scale C n
  many : Φ n ≤ depth L D n W
  low : x/(2*n) ≤ depth L D n W
  high : (depth L D n W:ℝ) ≤ x/n
  family : IntegralFamily n (depth L D n W) M L (ratio a b) A F
  fill : Fill F n (depth L D n W) M (panelExponent A) K (ratio a b) x y
    (tiles a (a+b) W F.I F.x (panelExponent A) (depth L D n W))
    (tiles b (a+b) W F.I F.y (panelExponent A) (depth L D n W))

theorem Step.level (s : Step a b W L D n M A C K x y F)
    (hn : 513 ≤ n) (ha : 1 ≤ A) (bound : K ≤ C) :
    Level A C (ratio a b) x n M (depth L D n W) y :=
  make_level hn ha bound s.family s.fill s.scale s.many s.low s.high

def Ready (δ A C K : ℝ) (L D n : ℕ) :=
  513 ≤ n ∧ ∀ a b W : ℕ, 0 < a+b → 0 < W → ∀ x : ℝ, vol x = W →
    δ ≤ ratio a b → ratio a b ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
    ∀ M : ℕ, M^2 ≤ n → ∃ y F, Step a b W L D n M A C K x y F

structure Bounds (δ A C K : ℝ) : Prop where
  one : 1 ≤ A
  scale : 1 ≤ C
  outer : A+42 ≤ C
  margin : K ≤ C
  spare : 2 ≤ δ*C

theorem supply (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ A C K : ℝ, ∃ D : ℕ, Bounds δ A C K ∧
      ∀ᶠ n : ℕ in atTop, Ready δ A C K L D n := by
  obtain ⟨A,ha,N,provide⟩ := integral_lists hd hh hl
  obtain ⟨K,D,dp,N',fit⟩ := geometry hd hl ha (panel_positive ha)
  let C := max (A+42) (max K (2/δ))
  have ac : A+42 ≤ C := le_max_left ..
  have dc : K ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cp : 1 ≤ C := dp.trans dc
  have enough : 2 ≤ δ*C := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact (le_max_right ..).trans (le_max_right ..)
  refine ⟨A,C,K,D,⟨ha,cp,ac,dc,enough⟩,?_⟩
  filter_upwards [eventually_scale cp,eventually_ge_atTop N,eventually_ge_atTop N',
    eventually_ge_atTop 513] with n sc big first hn
  refine ⟨hn,?_⟩
  intro a b W p wp x hx lo hi large M hm
  have np : 0 < n := by omega
  have np' : 0 < (n:ℝ) := by positivity
  obtain ⟨many,low,high,fill⟩ := fit n first (ratio a b) x lo hi large
  obtain ⟨F,f⟩ := provide n big _ lo hi M hm _ many
  obtain ⟨y,u,v,z⟩ := fill M F f
  have e : y ≤ x := by
    let q := SharpBoundary.quotient L D n x
    have h := mul_le_mul_of_nonneg_left sc.small_scale (Nat.cast_nonneg (α:=ℝ) q)
    have u := mul_le_mul_of_nonneg_right dc (Nat.cast_nonneg (α:=ℝ) q)
    have v := mul_le_mul_of_nonneg_right u (zero_le_one.trans (scale_one hn))
    linarith only [h,v,z.big,(le_div_iff₀ np').mp high]
  have le : F.I ≤ W := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [← z.size,←hx,vol,vol]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨y,F,le,sc,?_,?_,?_,?_,?_⟩
  all_goals rw [depth_eq np hx wp]
  · exact many
  · exact low
  · exact high
  · exact f
  · exact layout p hx wp f.fits.copies z

end
end ThinMatmul.IntegerScale
