import GrowBase
import GrowDeficit
import GrowPower
import GrowPrecision
import GrowLimit

/-! The two log-width deficits in the proof of Lemma 3.1.
The error is uniform in the field and in the indicated aspect interval. -/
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

open Topology

theorem deficit_width (hd : 0<δ) (hu : δ≤1/4) (U : ℝ → ℝ)
    (h : Tendsto (fun y => U y/√y) atTop atTop) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ y:ℝ in atTop, ∀ ρ:ℝ, 2*δ≤ρ → ρ≤1-2*δ → ∀ (K:Type u) [Field K],
        Bound K ρ y (-(U y)) (1+ε y) := by
  obtain ⟨H,hH,avail⟩ := ordinary.{u} hd hu
  let b := fun y => Real.exp (-((min (U y) y)^2/(65536*y))) + 42*(ell y:ℝ)/y
  obtain ⟨lim,big⟩ := deficit_limit h
  refine ⟨fun y => 64*b y,by simpa only [mul_zero] using lim.const_mul 64,?_⟩
  filter_upwards [avail,big,lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6))]
    with y ⟨hy,cap,w⟩ enough small
  have yp : 0 < y := by linarith
  have pay : 1/y ≤ b y := by
    have one : 1 ≤ (ell y:ℝ) := (log_one yp.le).trans (Nat.le_ceil _)
    exact (div_le_div_of_nonneg_right (show 1 ≤ 42*(ell y:ℝ) by linarith) yp.le).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  intro ρ lo hi K inst
  obtain ⟨r,rank,cost⟩ := w.deficit hd hy hH (min_le_right (U y) y)
    (by linarith only [cap,enough]) le_rfl pay small.le le_rfl ρ lo hi K
  refine ⟨r,rank.transfer (crop K le_rfl le_rfl ?_),cost⟩
  exact Nat.ceil_mono (Fine.mono (by linarith [min_le_left (U y) y]))

theorem power_deficit (hd : 0<δ) (hu : δ≤1/4) {a : ℝ} (ha : 1≤a) :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ y:ℝ in atTop,
      ∀ ρ:ℝ, 2*δ≤ρ → ρ≤1-2*δ → ∀ (K:Type u) [Field K],
        Bound K ρ y (-(C*√(y*Rate.h y))) (1+128/y^a) := by
  obtain ⟨H,hH,avail⟩ := supply.{u} hd hu
  obtain ⟨C,hC,cut⟩ := power_tail ha
  refine ⟨C,hC,?_⟩
  have large := tendsto_rpow_atTop (by linarith : 0<a+1)
  filter_upwards [large.eventually avail,precision ha δ H hd hH,cut] with y run funds prob
  obtain ⟨hy,le,lg,cap,fee,price,_⟩ := funds
  obtain ⟨_,big,up,tail,small⟩ := prob
  have yp : 0<y := by linarith
  have w := run y hy le lg (cap.trans (show √y≤y by nlinarith [sq_sqrt yp.le]))
  have lb := price.trans (le_add_of_nonneg_right (by positivity : 0≤1/y^a))
  have z := w.deficit hd hy hH up (by linarith only [big,cap]) le lb small (add_le_add tail fee)
  rw [show 128/y^a = 64*(1/y^a+1/y^a) by ring]
  exact z

end ThinMatmul.Border.Grow
end
