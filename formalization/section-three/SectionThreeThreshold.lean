import SectionThreeSeed
import GrowInduct
import GrowSurplus

/-! Theorem 1.3 from narrow panels and the many-root construction.
Restricting the aspect cutoff leaves room for the panel seed and
enlarges the range of proportions covered by the width estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real
open Rate (ell)
open Tail.Toss (κ)
universe u
variable {δ : ℝ}

/-- Initialize each forest with the same narrow panels as in Lemma 3.1. -/
theorem narrow_supply (hd : 0<δ) (hs : δ≤1/128) : Supply.{u} δ := by
  have hu : δ≤1/4 := by linarith
  obtain ⟨R,hr,all⟩ := induct.{u} hd hu
  obtain ⟨A,Z,D,sc,ends,high⟩ := scale_up hd hu hr
  let H := 10*Z+16*(D+1)
  refine ⟨H,by unfold H;linarith [sc.bp],?_⟩
  filter_upwards [config_exists sc ends high hr,narrow_seed.{u} hd hs] with x e panels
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

theorem narrow_sharp (δ : ℝ) (hd : 0 < δ) (_hu : δ ≤ 1/4) : Sharp.{u} δ := by
  let ν := min δ (1/128)
  have pos : 0 < ν := lt_min hd (by norm_num)
  have le : ν ≤ δ := min_le_left ..
  obtain ⟨H,hH,run⟩ := narrow_supply.{u} pos (min_le_right ..)
  let A := 4000*(H/(8*ν^2)+10)+42
  have nn : 0 ≤ H/(8*ν^2) := by have := zero_le_one.trans hH; positivity
  have ha : 1 ≤ A := by unfold A; linarith
  refine ⟨64*A,by linarith,?_⟩
  filter_upwards [run,eventual_budget pos hH,eventual_budget pos ha,eventually_ge_atTop (1024:ℝ)]
    with y ok h budget hy
  have yp : 0 < y := by linarith
  have pay : H*(ell y:ℝ)^3 ≤ y := by
    have a := (div_le_iff₀ (sqrt_pos_of_pos yp)).mp h.2.2.2
    nlinarith [sq_sqrt yp.le]
  have w := ok y hy le_rfl h.2.1 pay
  have small : A*((ell y:ℝ)^3+0)/√y ≤ 1/6 := by
    rw [add_zero]
    exact budget.2.2.2
  intro ρ lo hi K inst
  have r := w.surplus pos hy hH (le_refl 0) small ρ (by linarith) (by linarith) K
  rw [mul_assoc 64 A,mul_div_assoc 64]
  simpa only [Bound,add_zero] using r

theorem narrow_border_threshold {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ C : ℝ, 0 < C ∧ ∀ p₁ p₂ : ℝ, a ≤ p₁ → p₁ ≤ b → p₁+p₂=2 →
      ∀ N : ℝ, 2 ≤ N → ∀ (K : Type u) [Field K],
        ∃ r : ℕ, Ranked r (multiplication K ⌈N^p₁⌉₊ ⌈N^p₂⌉₊ ⌈N^(p₁*p₂/2)⌉₊) ∧
          (r:ℝ) ≤ (2+C*Rate.h (logb 2 N)^3/√(logb 2 N))*N^2 :=
  of_sharp narrow_sharp ha hb

theorem narrow_border_square :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, k ≤ ⌈√(N:ℝ)⌉₊ →
      ∀ (K : Type u) [Field K], ∃ r : ℕ, Ranked r (multiplication K N N k) ∧
        (r:ℝ) ≤ (2+C*Rate.h (logb 2 N)^3/√(logb 2 N))*(N:ℝ)^2 :=
  square_of_sharp narrow_sharp

end ThinMatmul.Border.Grow
end
