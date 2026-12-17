import GrowTopDef

/-! Additional column bits can be funded by asking the occupation
process to exceed half of its duration by a larger amount. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ThinMatmul.Border.Grow
open Real
open Rate (ell)
open Tail.Toss (κ)
universe u

theorem Window.surplus {δ H y U : ℝ} (w : Window.{u} δ H y y)
    (hd : 0<δ) (hx : 1024≤y) (hp : 1≤H) (up : 0≤U)
    (small : (4000*(H/(8*δ^2)+10)+42)*((Rate.ell y:ℝ)^3+U)/√y ≤ 1/6) :
    ∀ ρ:ℝ, 2*δ ≤ ρ → ρ ≤ 1-2*δ → ∀ (K:Type u) [Field K],
      Bound K ρ y U (2+64*((4000*(H/(8*δ^2)+10)+42)*((Rate.ell y:ℝ)^3+U)/√y)) := by
  intro ρ lo hi
  obtain ⟨ns,len,_,⟨n,mem,heavy⟩,build⟩ := w
  let A := H/(8*δ^2)
  let t := (ell y:ℝ)^3 + U
  let B := A*t
  let b := (4000*(A+10)+42)*t/√y
  have yp : 0 < y := by linarith
  have sy : √y ≤ y := by nlinarith [sq_sqrt yp.le]
  have lp : 1 ≤ (ell y:ℝ) := by
    apply le_trans _ (Nat.le_ceil (Rate.h y))
    rw [Rate.h,le_logb_iff_rpow_le (by norm_num) (by positivity),rpow_one]
    linarith
  have lt : (ell y:ℝ) ≤ t := by
    have h : (ell y:ℝ) ≤ (ell y:ℝ)^3 := le_self_pow₀ lp (by decide)
    exact h.trans (le_add_of_nonneg_right up)
  have tp := lp.trans lt
  have kp : 8*δ^2 ≤ κ ρ := by
    unfold κ
    linarith only [mul_le_mul lo (by linarith : 2*δ ≤ 1-ρ)
      (by positivity) ((by positivity : 0 ≤ 2*δ).trans lo)]
  have ap : 1 ≤ A := by
    unfold A
    rw [le_div_iff₀ (by positivity)]
    have du : δ ≤ 1/4 := by linarith
    nlinarith
  have bp : 1 ≤ B := one_le_mul_of_one_le_of_one_le ap tp
  have budget : H*(ell y:ℝ)^3 + U ≤ κ ρ*B := by
    have e : 8*δ^2*B = H*t := by unfold B A;field_simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right kp (zero_le_one.trans bp))
    rw [e]
    unfold t
    linarith only [le_mul_of_one_le_left up hp]
  have lb : 1/y ≤ b := by
    refine (one_div_le_one_div_of_le (by positivity : 0 < √y) sy).trans ?_
    exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith) tp)
      (sqrt_nonneg _)
  refine build (B:=B) (q:=2) (b:=b) (by norm_num) le_rfl lb small ?_ ρ lo hi budget
  have val := Occupancy.multi_lower hx heavy mem bp
  have mass : 4000*((B+(ns.length:ℝ))/√y) ≤ 4000*(A+10)*t/√y := by
    rw [←mul_div_assoc]
    unfold B
    exact div_le_div_of_nonneg_right (by linarith only [len,lt]) (sqrt_nonneg _)
  have fee : 42*(ell y:ℝ)/y ≤ 42*t/√y := by
    refine (div_le_div_of_nonneg_right (by linarith only [lt] : 42*(ell y:ℝ) ≤ 42*t) yp.le).trans ?_
    exact div_le_div_of_nonneg_left (by have := zero_le_one.trans tp; positivity) (by positivity) sy
  unfold b
  simp only [div_eq_mul_inv] at mass fee val ⊢
  linarith only [mass,fee,val]

end ThinMatmul.Border.Grow
end
