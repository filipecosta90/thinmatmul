import MeshPolynomial
import TiltClock
import RamCurved

/-! Use one fixed tensor power for the whole family. Each query to
the smaller program can afford the entire integer search, including
discarded schedules and the checks of their addresses. -/
set_option exponentiation.threshold 1024
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

open Real Filter WordRAM PackedRam
variable {t : ℕ} {p q x y w R : ℝ}

def Paid (P : ParserCharge) (T : Tariff) (p q y x w : ℝ) :=
  let k := power P T
  let t := k+3
  let a := side (p*(x/t))
  let b := side (q*(x/t))
  let c := side (y*(x/t))
  let Q := (build a b c).P
  Q.Correct ∧ (Q.work:ℝ) ≤ 2^(w*(x/t)) ∧
    ∀ {U : Type} [AddCommGroup U] {l : List (Digit U)} {h C : ℕ}, 0 < h →
      2^(16*h) ≤ side (p*x)*side (y*x) →
      0 < lengthBits 0 l → lengthBits 0 l ≤ C*h → Valid l →
      BoundaryMeter C h (side (p*x)) (side (q*x)) (side (y*x)) k l Q
        (charge P T a b c) (wideRate C t (rootPrice k) * (2:ℝ)^(w*x))

theorem paid (P : ParserCharge) (T : Tariff) (ht : t = power P T+3)
    (work : ((build (side (p*(x/t))) (side (q*(x/t))) (side (y*(x/t)))).P.work:ℝ)
      ≤ 2^(w*(x/t))) : Paid P T p q y x w := by
  have pos : 0<t := by omega
  let a := side (p*(x/t))
  let b := side (q*(x/t))
  let c := side (y*(x/t))
  have valid := (build a b c).valid
  dsimp only [Paid]
  rw [←ht]
  refine ⟨valid,work,?_⟩
  intro U _ l h C hh budget hs fit ok
  have ar := wide_run hh budget (side_pos _) hs fit ok (side_pos _) (side_pos _) (side_pos _)
    (scale_le pos p x) (scale_le pos q x) (scale_le pos y x) _ valid
    (show (((build a b c).P.work:ℝ))^t ≤ (2:ℝ)^(w*x) by
      apply (pow_le_pow_left₀ (Nat.cast_nonneg _) work t).trans
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      exact le_of_eq (by congr 1;field_simp)) (rootPrice (power P T))
  subst t
  exact WideRun.meter ar valid (side_pos _) (side_pos _) (side_pos _)
    (affordable P T (side_pos _) (side_pos _) (side_pos _))

theorem time (P : ParserCharge) (T : Tariff) (hc : 1 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x : ℝ in atTop, ∀ s : Size, s.a+s.b ≤ R →
      ∀ p q y : ℝ, [p,q,y].Perm [s.a,s.b,s.c] →
        Paid P T p q y x (s.x+M*(logb 2 x/x)^(2/5:ℝ)) := by
  obtain ⟨D,_,h⟩ := generated T
  let t := power P T+3
  have ht : 0<t := by unfold t;omega
  let B := (1+2*R)*(t:ℝ)^(2/5:ℝ)
  have rp : 0 < R := by linarith
  refine ⟨|D| * B,by unfold B; positivity,?_⟩
  filter_upwards [(smaller_scale ht).eventually (eventually_ge_atTop (R+2))]
    with x hx
  intro s big p q r perm
  have py : 0 < x/t := by linarith
  have raised := perm.map (fun v => v*(x/t))
  have w := h (s.scale (x/t) py) _ _ _ raised
  apply paid P T (t:=t) rfl
  refine w.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [Aspect.homogeneous,add_mul s.x]
  apply add_le_add_right
  calc
    _ ≤ |D| * (1+(s.scale (x/t) py).err) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [(s.scale (x/t) py).err_nonneg])
    _ ≤ |D| * ((1+2*R)*(logb 2 (x/t)/(x/t))^(2/5:ℝ)*(x/t)) :=
      mul_le_mul_of_nonneg_left (Aspect.err_scaled s py hc big hx) (abs_nonneg _)
    _ ≤ |D| * ((1+2*R)*((t:ℝ)^(2/5:ℝ)*(logb 2 x/x)^(2/5:ℝ))*(x/t)) := by
      have v := scaled_log (y:=2/5) ht (by linarith : 2 ≤ x/t) (by norm_num)
      gcongr
    _ = _ := by unfold B; ring

end ThinMatmul.Aspect.Mesh
