import GapScale

/-! Stability of the normalized threshold after grouping and rounding.
The proof allows a loss of a quarter of the gap on the grouped side. -/
namespace ThinMatmul.WordRAM
open Real Cascade
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


private theorem harmonic_floor {w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (left : A ≤ u) (right : B ≤ v) (L : A+B ≤ w) (hw : 0 < w) :
    A*B/w ≤ u*v/(u+v) := by
  rw [div_le_div_iff₀ hw (by positivity),mul_add]
  calc
    _ ≤ u*v*A + u*v*B := by
      have c₁ := mul_le_mul_of_nonneg_left right (mul_nonneg hu.le hA)
      have c₂ := mul_le_mul_of_nonneg_left left (mul_nonneg hv.le hB)
      linarith only [c₁,c₂]
    _ ≤ _ := by rw [← mul_add]; gcongr

set_option maxHeartbeats 600000 in
theorem factor_ratio {w : ℝ} (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (he : 0 < ε) (small : ε ≤ κ ρ) (hy : 0 < y) (room : 4 ≤ ε*y)
    (left : 2*(1-ρ)*y ≤ u) (left' : u ≤ 2*(1-ρ)*y+2)
    (right : (2*ρ-ε/4)*y ≤ v) (right' : v ≤ 2*ρ*y+2)
    (mid : w ≤ (κ ρ-ε)*y+1) (hw : 0 ≤ w) :
    ∃ x r : ℝ, δ/4 ≤ r ∧ r ≤ 1-δ/4 ∧ 0 ≤ x ∧ ε/4 ≤ κ r ∧
      2*(1-r)*x = u ∧ 2*r*x = v ∧ w ≤ (κ r-ε/4)*x := by
  have hp : 0 < ρ := hd.trans_le lo
  have hq : 0 < 1-ρ := by linarith
  have le : ε ≤ 2*ρ := small.trans (by unfold κ; nlinarith)
  have va : δ ≤ 2*ρ-ε/4 := by linarith
  have ua : δ ≤ 2*(1-ρ) := by linarith
  have U := (mul_le_mul_of_nonneg_right ua hy.le).trans left
  have V := (mul_le_mul_of_nonneg_right va hy.le).trans right
  have hu : 0 < u := lt_of_lt_of_le (by positivity) U
  have hv : 0 < v := lt_of_lt_of_le (by positivity) V
  have us : 0 < u+v := by positivity
  have ey : 2 ≤ y := by
    have l : ε ≤ 2 := by linarith
    linarith only [room,mul_le_mul_of_nonneg_right l hy.le]
  have cap : u+v ≤ 4*y := by linarith only [left',right',ey]
  let r := v/(u+v)
  let x := (u+v)/2
  have xp : 0 < x := by unfold x; positivity
  have eq : 2*r*x = v := by unfold r x; field_simp
  have a : 2*(1-r)*x = u := by linarith [show 2*x=u+v by unfold x;ring]
  have bound : (δ/4)*(u+v) ≤ δ*y := by linarith [mul_le_mul_of_nonneg_left cap hd.le]
  have lb : δ/4 ≤ r := (le_div_iff₀ us).mpr (bound.trans V)
  have ub : r ≤ 1-δ/4 := (div_le_iff₀ us).mpr (by linarith only [bound,U])
  have gain : κ r*x = u*v/(u+v) := by
    unfold κ r x
    field_simp
    ring
  have l := harmonic_floor (w:=2*y) hu hv (by positivity : 0 ≤ 2*(1-ρ)*y)
    (by have := hd.trans_le va; positivity : 0 ≤ (2*ρ-ε/4)*y) left right
    (by linarith [mul_pos he hy]) (by positivity)
  rw [show (2*(1-ρ)*y)*((2*ρ-ε/4)*y)/(2*y) =
      κ ρ*y - (1-ρ)*(ε/4)*y by unfold κ; field_simp,← gain] at l
  have last : w ≤ (κ r-ε/4)*x := by
    have xc : x ≤ 2*y := by unfold x; linarith only [cap]
    linarith only [mid,l,room,mul_le_mul_of_nonneg_left xc he.le,mul_pos (mul_pos hp he) hy]
  exact ⟨x,r,lb,ub,xp.le,sub_nonneg.mp (nonneg_of_mul_nonneg_left (hw.trans last) xp),a,eq,last⟩

end
end ThinMatmul.WordRAM
