import FlexEndsRoom

/-! The final strips are thin relative to both target sides. We also need
an upper bound on the number of contraction blocks per strip. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}
open Fine (pow size goal left right)
variable {x E : ℝ}

theorem Scale.remain (sc : Scale δ C K A B M) (big : M*L^3 ≤ (d:ℝ))
    (l : 16 ≤ L) (wl : d ≤ 3*w) : 0 < w := by
  have lp : 0 < L := by linarith
  have mp : 0 < M := by linarith [sc.mp]
  have p : 0 < d := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) big)
  omega

theorem Good.end_logs (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M)
    (endp : EndScale δ A B M E) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (l : 16 ≤ L) (time : (i:ℝ) ≤ 10*L)
    (wl : d ≤ 3*w) (eq : s+w=⌊2*x-2*d⌋₊) :
    lg (V 1)+L ≤ left ρ x ∧ lg (V 2)+L ≤ right ρ x ∧
    right ρ x+1 ≤ lg (V 2)+((w:ℝ)-(E+1)*L^3) := by
  have dp := sc.dp
  have rp : 0 ≤ ρ := by linarith
  have rq : 0 ≤ 1-ρ := by linarith
  have wp := Nat.cast_nonneg (α:=ℝ) w
  have lp : 0 < L := by linarith
  have ep := zero_lt_one.trans_le endp.ep
  have bp := zero_lt_one.trans_le sc.bp
  have price : 0 ≤ B*i*L^2 := by positivity
  have extra : 0 ≤ (E+1)*L^3 := by positivity
  obtain ⟨wlow,whi⟩ := window eq (sc.remain big l wl)
  obtain ⟨near,space,_⟩ := h.finish sc endp big l wl time
  unfold z at near
  have a := mul_le_mul_of_nonneg_right lo wp
  have b := mul_le_mul_of_nonneg_right hi wp
  refine ⟨?_,?_,?_⟩
  · unfold left
    linarith only [space,(abs_le.mp near).1,(abs_le.mp h.area).2,b,
      mul_le_mul_of_nonneg_left wlow rq,extra,l,price]
  · unfold right
    linarith only [space,(abs_le.mp near).2,a,
      mul_le_mul_of_nonneg_left wlow rp,extra,l,price]
  · unfold right
    linarith only [space,(abs_le.mp near).1,b,
      mul_le_mul_of_nonneg_left whi rp,rq,l,price,extra]

theorem small_side {j : ℕ} {t : ℝ} (jp : 0 < j) (xp : 128 ≤ x)
    (log : logb 2 (2+x) ≤ L) (thin : lg j+L ≤ t) :
    (j:ℝ) ≤ (1/x)*size t := by
  have xp' : 0 < x := by linarith
  have xl : logb 2 x ≤ L := (logb_le_logb_of_le (by norm_num) xp' (by linarith)).trans log
  have u := Fine.mono ((add_le_add_right xl (lg j)).trans thin)
  rw [Fine.prod] at u
  unfold lg pow at u
  rw [rpow_logb (by norm_num) (by norm_num) (by positivity),
    rpow_logb (by norm_num) (by norm_num) xp'] at u
  rw [one_div,le_inv_mul_iff₀ xp',mul_comm]
  exact u.trans (Nat.le_ceil _)

theorem opposite {j : ℕ} {r v : ℝ} (jp : 0 < j)
    (thin : r+1 ≤ lg j+v) (rp : 0 ≤ r) :
    (size r:ℝ) ≤ j*pow v := by
  have u := Fine.mono ((Fine.side_max rp).trans thin)
  rw [Fine.prod] at u
  unfold lg pow at u
  rw [rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr (Fine.side_pos r)),
    rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr jp)] at u
  exact u

end ThinMatmul.Border.Flex
