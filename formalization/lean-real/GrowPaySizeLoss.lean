import GrowSetup

/-! Uniform relative losses. Every group shared across a root is paid
for by the same reciprocal-scale allowance. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Grow
open Real Paired Fine
open Rate (ell)
noncomputable section
variable {δ c x K : ℝ} {t n q j I ℓ : ℕ} {a : Tail.Jobs}
variable {R y : ℝ} {J : ℕ}


theorem scale_bound (hx : 128≤x) : x ≤ pow (ell x) := by
  have p : 0 < 2+x := by linarith
  have e := mono (Nat.le_ceil (Rate.h x))
  unfold Rate.h pow at e
  rw [rpow_logb (by norm_num) (by norm_num) p] at e
  exact le_trans (by linarith : x≤2+x) e

theorem time_bound (hr : 1≤R) (hl : 16 ≤ ell x)
    (hn : R*(ell x:ℝ)^3 ≤ n) (nx : (n:ℝ)≤x) (ht : (t:ℝ) ≤ R*ell x) :
    (t:ℝ) ≤ x := by
  have hi := big hl
  have e : (ell x:ℝ)≤(ell x:ℝ)^3 := le_self_pow₀ (by linarith) (by decide)
  exact ht.trans ((mul_le_mul_of_nonneg_left e (by linarith : 0≤R)).trans (hn.trans nx))

theorem root_cost (hl : 16 ≤ ell x) (hx : 128≤x) (ht : (t:ℝ) ≤ x) :
    1-1/x ≤ ((1-Grid.loss (grid (ell x)))^11)^t ∧
    (t:ℝ)*leak (ell x) ≤ 1/x := by
  let u := pow (ell x)
  have bigU : x ≤ u := scale_bound hx
  have px : 0<x := by linarith
  have pu := px.trans_le bigU
  have tx : 22*t*x ≤ u^3 := by
    rw [show u^3=u*u*u by ring,mul_assoc (22:ℝ)]
    have le : 22*t≤u*u := mul_le_mul (by linarith : 22≤u) (ht.trans bigU)
      (Nat.cast_nonneg _) pu.le
    rw [←mul_assoc]
    exact mul_le_mul le bigU px.le (by positivity)
  have leak_eq : leak (ell x) = (u^3)⁻¹ := by
    unfold u
    rw [leak,inverse,ppower]
    congr 2
    push_cast
    ring
  have d : 22*t*leak (ell x) ≤ 1/x := by
    rw [leak_eq]
    field_simp
    linarith
  have loss : Grid.loss (grid (ell x)) ≤ 2*leak (ell x) := by
    rw [Grid.loss,grid_eq,leak,inverse,←div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (by norm_num) (pos _) (mono _)
    linarith [big hl]
  have b := mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg (α:=ℝ) t)
  refine ⟨?_,?_⟩
  · have h := Global.retained (11*t) (show Grid.loss (grid (ell x)) ≤ 1 by
      linarith [(Grid.range (grid_fine hl)).2])
    rw [←pow_mul]
    push_cast at h
    linarith only [h,d,b]
  have nn : 0≤(t:ℝ)*leak (ell x) := mul_nonneg (Nat.cast_nonneg _) (pos _).le
  linarith only [nn,d]

end
end ThinMatmul.Border.Grow
