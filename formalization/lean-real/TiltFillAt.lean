import TiltFillFloor
import TiltFillSides

/-! Choosing the two repetition counts for an actual list. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real ShortListScale BudgetTransfer
noncomputable section

variable {n q L B M : ℕ} {δ ρ A R D x : ℝ}

theorem geometry_at (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (hl : 2 ≤ (L:ℝ)) (ha : 1 ≤ A) (hb : 1 ≤ B) (hq : 1 ≤ q)
    (s : A ≤ scale n) (r : 0 ≤ R) (base : A+B+4 = 2*δ*R)
    (allow : L+A ≤ D) (limit : R+3*A+2 ≤ D)
    (first : (q:ℝ)*((n:ℝ)+L*scale n+(R+A)) ≤ x)
    (last : x ≤ (q:ℝ)*((n:ℝ)+L*scale n+(R+A)) + 2*q)
    (F : Formula) (f : IntegralFamily n q M L ρ A F) :
    ∃ y : ℝ, ∃ u v : ℕ, Fill F n q M B D ρ x y u v := by
  let y := logb 2 (F.I:ℝ)/2
  have eq : 2*y = logb 2 (F.I:ℝ) := by unfold y; ring
  obtain ⟨small,big,low,high⟩ :=
    dimensions_bounds ha hl s allow first last (y:=y) (by rw [eq]; exact f.copies)
  have qp : (0:ℝ) ≤ q := by positivity
  have yp : 0 ≤ y := (mul_nonneg qp (zero_le_one.trans (ha.trans s))).trans small
  have rp : 0 < ρ := hd.trans_le lo
  have lp : 0 < 1-ρ := by linarith
  have room (p : ℝ) (h : 2*δ ≤ p) : (A+B+4)*q ≤ p*(x-y-(n:ℝ)*q) := by
    rw [base,mul_assoc]
    exact mul_le_mul h low (by positivity) (by linarith)
  have positive := le_min_iff.mp f.fits.fits
  obtain ⟨u,rows,ur,up⟩ := side_fill hb hq (f.fits.nonempty.trans_le positive.1)
    (by positivity) (by linarith only [(abs_le.mp f.rows).2])
    (room (2*(1-ρ)) (by linarith))
  obtain ⟨v,cols,vr,vp⟩ := side_fill hb hq (f.fits.nonempty.trans_le positive.2)
    (by positivity) (by linarith only [(abs_le.mp f.cols).2])
    (room (2*ρ) (by linarith))
  refine ⟨y,u,v,small,big,?_,rows,cols,le_min ur vr,?_,?_⟩
  · rw [vol,eq]
    exact Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast f.fits.copies)
  · convert both_round (by positivity) (by positivity) up vp using 1
    ring
  · have ks : κ ρ ≤ 1 := by unfold κ; nlinarith [sq_nonneg (2*ρ-1)]
    have rem : 0 ≤ x-y-(n:ℝ)*q := le_trans (by positivity) low
    have cost := (mul_le_of_le_one_left rem ks).trans high
    have extra := mul_le_mul_of_nonneg_right limit qp
    have wk := (abs_le.mp f.width).1
    unfold κ at cost ⊢
    linarith only [cost,extra,wk]

end
end ThinMatmul.Cascade
