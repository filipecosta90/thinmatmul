import SectionThreeSteerState

/-! At the stopping scale the entire accumulated grid shift fits
inside the remaining side margin. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ThinMatmul.Border.Grow.Steer
open Paired Real
open Fine (lg pow size prod pos mono right goal)
open Rate (ell)
open Tail.Toss (κ)
open Occupancy (multi)
universe u
variable {K : Type u} [Field K]
variable {δ R A Z D x ρ T Δ : ℝ} {d s w i J : ℕ} {V : Box}
variable (h : Config δ R A Z D x ρ d) (a₀ : Line δ R A Z x ρ d s w i J V T Δ)
include h a₀

theorem margins :
    |Flex.z ρ d s V| ≤ δ*w ∧
    (V 2:ℝ) ≤ (1/x)*size (right ρ x) ∧
    (size (right ρ x):ℝ) ≤ V 2 * pow ((w:ℝ)-(1510*R+1)*(ell x:ℝ)^3) := by
  have l := Fine.big h.hl
  have dp := h.sc.dp
  have rp := h.rp
  have bp := h.sc.bp
  have rl : 0 ≤ ρ := by linarith [h.lo]
  have ru : ρ ≤ 1 := by linarith [h.hi]
  have xp : 0 < x := by linarith [h.xp]
  have L : 1 ≤ (ell x:ℝ) := by linarith
  have cube := one_le_pow₀ (n:=3) L
  have line := le_self_pow₀ L (by decide : (3:ℕ)≠0)
  obtain ⟨r,t⟩ := h.endp.room h.sc h.big l a₀.rem
  have raw : |Flex.deficit x ρ Δ w V| ≤ δ*w/2 := by
    apply a₀.state.balance.trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) w)]
  have pay : Δ+1 ≤ δ*w/2 := by
    have cnt := mul_le_mul_of_nonneg_right a₀.count
      (by positivity : 0 ≤ 10*R*(ell x:ℝ)^2)
    linarith only [t,a₀.state.debit.2,cnt,cube,
      show 0 ≤ R*(ell x:ℝ)^3 by positivity,show 0 ≤ Z*(ell x:ℝ)^3 by positivity]
  have free : (1510*R+1)*(ell x:ℝ)^3 + ell x + 2 ≤ δ*w := by
    linarith only [t,line,cube,show 0 ≤ δ*(w:ℝ) by positivity,
      show 0 ≤ Z*(ell x:ℝ)^3 by positivity]
  obtain ⟨low,high⟩ := Flex.window a₀.eq (h.sc.remain h.big l a₀.rem)
  have near : |Flex.z ρ d s V| ≤ δ*w := by
    unfold Flex.deficit at raw
    rw [Flex.z,abs_le]
    constructor <;> linarith only [(abs_le.mp raw).1,(abs_le.mp raw).2,pay,a₀.state.debit.1,
      mul_le_mul_of_nonneg_left low rl,mul_le_mul_of_nonneg_left high rl,ru,show 0≤δ*(w:ℝ) by positivity]
  refine ⟨near,Flex.small_side (a₀.state.pos 2) h.xp (ell_log x) ?_,
    Flex.opposite (a₀.state.pos 2) ?_ (by unfold right;positivity)⟩
  · unfold Flex.z at near
    unfold right
    linarith only [free,(abs_le.mp near).2,mul_le_mul_of_nonneg_left low rl,
      mul_le_mul_of_nonneg_right h.lo (Nat.cast_nonneg (α:=ℝ) w),
      show 0 ≤ (1510*R+1)*(ell x:ℝ)^3 by positivity]
  · unfold Flex.z at near
    unfold right
    linarith only [free,l,ru,(abs_le.mp near).1,mul_le_mul_of_nonneg_left high rl,
      mul_le_mul_of_nonneg_right h.hi (Nat.cast_nonneg (α:=ℝ) w)]

theorem wide {u : ℝ} (wu : w < d) (near : |Flex.z ρ d s V| ≤ δ*w)
    (paid : (10*Z+6*(D+1)+2)*(ell x:ℝ)^3 + u ≤ κ ρ*(T-(s:ℝ)/2)) :
    size (goal ρ x + u) ≤ V 0 := by
  have l := Fine.big h.hl
  have sc := h.sc
  have dp := sc.dp
  have rl : 0 ≤ ρ := by linarith [h.lo]
  have ru : ρ ≤ 1 := by linarith [h.hi]
  have kp := Tail.Toss.kappa_range rl ru
  have wp : (w:ℝ) ≤ d := by exact_mod_cast wu.le
  have room := (Flex.window a₀.eq (sc.remain h.big l a₀.rem)).2
  have cube := one_le_pow₀ (n:=3) (show 1 ≤ (ell x:ℝ) by linarith)
  have small : x-(s:ℝ)/2 ≤ 2*(D+1)*(ell x:ℝ)^3 := by
    have one : 1 ≤ (D+1)*(ell x:ℝ)^3 :=
      one_le_mul_of_one_le_of_one_le (by linarith [sc.mp]) cube
    linarith only [room,wp,h.cap,one]
  have mp : 0 < D := by linarith [sc.mp]
  have loss : κ ρ*(x-(s:ℝ)/2) ≤ 2*(D+1)*(ell x:ℝ)^3 :=
    (mul_le_mul_of_nonneg_left small kp.1).trans
      (mul_le_of_le_one_left (by positivity) kp.2)
  have f : |2*ρ-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have zcap : (2*ρ-1)*Flex.z ρ d s V ≤ (D+1)*(ell x:ℝ)^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    have dcap := mul_le_mul_of_nonneg_right sc.du (Nat.cast_nonneg (α:=ℝ) w)
    exact (mul_le_of_le_one_left (abs_nonneg _) f).trans
      (near.trans (by linarith only [dcap,wp,h.cap,Nat.cast_nonneg (α:=ℝ) w]))
  have bp := sc.bp
  have cost := mul_le_mul_of_nonneg_left a₀.count (by positivity : 0 ≤ Z*(ell x:ℝ)^2)
  apply Fine.small_power (a₀.state.pos 0)
  change κ ρ*x+u ≤ lg (V 0)
  linarith only [h.cap,a₀.state.width,paid,zcap,cost,cube,loss,show 0≤(D+1)*(ell x:ℝ)^3 by positivity]

theorem terminal {U B : ℝ} (wu : w < d)
    (price : (10*Z+6*(D+1)+2)*(ell x:ℝ)^3 + U ≤ Tail.Toss.κ ρ*B)
    (paid : (s:ℝ)/2+B ≤ T) :
    Earn K V J (size (right ρ x)) (size (goal ρ x + U)) (1-2*(1/x)) := by
  have l := Fine.big h.hl
  have p := h.xp
  have kp := (Tail.Toss.kappa_range (ρ:=ρ) (by linarith [h.lo,h.sc.dp])
    (by linarith [h.hi,h.sc.dp])).1
  obtain ⟨near,tiny,many⟩ := margins h a₀
  have wide := wide (u:=U) h a₀ wu near
    (price.trans (mul_le_mul_of_nonneg_left (by linarith only [paid]) kp))
  refine finish (Fine.side_pos _) ((div_le_iff₀ (by linarith : 0<x)).mpr (by linarith)) wide tiny ?_
  rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < x)]
  refine (mul_le_mul many (ell_pow p) (by linarith) (mul_nonneg (Nat.cast_nonneg _) (pos _).le)).trans ?_
  rw [mul_assoc,←Fine.prod,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (mono ?_).trans a₀.copies
  have z := mul_le_mul_of_nonneg_right a₀.count
    (show 0 ≤ 151*R*(ell x:ℝ)^2 by have := h.rp;positivity)
  have u : (ell x:ℝ) ≤ (ell x:ℝ)^3 := by
    simpa using pow_le_pow_right₀ (show (1:ℝ)≤ell x by linarith) (by decide : 1≤(3:ℕ))
  unfold credit
  linarith only [u,z]

theorem zero_stage {U B : ℝ} (end_game : w < d)
    (price : (10*Z+6*(D+1)+2)*(ell x:ℝ)^3 + U ≤ Tail.Toss.κ ρ*B) :
    Earn K V J (size (right ρ x)) (size (goal ρ x + U))
      (value B T s [] - (4*(([]:List ℕ).length:ℝ)+2)*(1/x)) := by
  simp only [value,multi,List.sum_nil,List.length_nil,Nat.cast_zero,add_zero,mul_zero,zero_add]
  split
  · next paid => exact terminal h a₀ end_game price paid
  have xp : 0<x := by linarith [h.xp]
  exact free (by rw [zero_sub]; exact neg_nonpos.mpr (by positivity))

end ThinMatmul.Border.Grow.Steer
end
