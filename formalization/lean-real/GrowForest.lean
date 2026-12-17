import GrowForestInitial

/-! From one recursion to a uniform family of width tests. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real
open Rate (ell)
open Fine (left right size pow goal)
open Tail.Toss (κ)
universe u
variable {δ H x y ρ U B b q : ℝ} {K : Type u} [Field K]

theorem supply_of_induct (hi : Induct.{u}) (hd : 0<δ) (hu : δ≤1/4) : Supply.{u} δ := by
  obtain ⟨R,hr,all⟩ := hi hd hu
  obtain ⟨A,Z,D,sc,ends,high⟩ := scale_up hd hu hr
  let H := 10*Z+16*(D+1)
  refine ⟨H,by unfold H;linarith [sc.bp],?_⟩
  filter_upwards [config_exists sc ends high hr,seed_panels.{u} hd hu] with x e panels
  obtain ⟨hx,d,room,slack,choose⟩ := e
  intro y hy le lg hi
  have cfg₀ := choose (1/2) (by linarith) (by linarith)
  have sm : 16*(d:ℝ) ≤ y := by
    unfold H at hi
    linarith only [cfg₀.cap,hi,mul_nonneg (zero_le_one.trans sc.bp)
      (by positivity : 0 ≤ (ell x:ℝ)^3)]
  let ns := plan d 0 ⌊2*y-2*d⌋₊
  obtain ⟨len,large,sum,_⟩ := schedule (show 128≤y by linarith) cfg₀.dp sm
  have mono : ell y ≤ ell x := Nat.ceil_mono
    (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0<2+y) (by linarith : 2+y≤2+x))
  have cnt : ns.length ≤ 10*ell x := len.trans (Nat.mul_le_mul_left _ mono)
  have cap : (ns.length:ℝ) ≤ 10*ell x := by exact_mod_cast cnt
  have smallSum : (ns.sum:ℝ) ≤ 2*y := by
    have t := (Nat.cast_le.mpr sum).trans (Nat.floor_le (show 0≤2*y-2*d by linarith))
    exact t.trans (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  refine ⟨ns,cap,smallSum,large,?_⟩
  intro B U q b q1 q2 b1 b2 occ ρ lo up step K inst
  have cfg := choose ρ lo up
  have cp : 0<Flex.c δ := by unfold Flex.c; positivity
  have cd : Flex.c δ ≤ δ := by
    unfold Flex.c
    have p := pow_le_of_le_one hd.le (show δ≤1 by linarith) (show (3:ℕ)≠0 by decide)
    linarith
  have dl : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by have := cfg.dp;omega)
  have small : 1/x≤1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨V,r,rank,paid,init,row,col⟩ := Fine.seed (panels d room K) hd
    (show δ≤ρ by linarith) (show ρ≤1-δ by linarith) cp cd dl (by positivity) slack small
  refine forest_at (U:=U) hd hu (by linarith) lg b1 b2 lo up q1 q2 rank paid
    (initial_volume row col) sm ?_
  intro J hJ
  have line := starting cfg hy le sm cnt init row col hJ
  have paidWidth : (10*Z+4*(D+1)+2)*(ell x:ℝ)^3+U ≤ κ ρ*B :=
    le_trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (show 10*Z+4*(D+1)+2 ≤ H by unfold H;linarith) (by positivity)) U) step
  refine (all K cfg line paidWidth).less (occ.trans ?_)
  have fee : (4*(ns.length:ℝ)+2)*(1/x) ≤ 42*(ell x:ℝ)/x := by
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith [Fine.big cfg.hl]) (by linarith)
  simpa only [value,Nat.cast_zero,zero_add] using
    sub_le_sub_left fee (value B 0 0 ns)

end ThinMatmul.Border.Grow
end
