import CatalogSearch

namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale
variable {A D ρ x y : ℝ} {q n u v L m : ℕ} {F : Formula}
noncomputable section

def rows (ρ x : ℝ) := side (2*(1-ρ)) x
def cols (ρ x : ℝ) := side (2*ρ) x

theorem bounds (ha : 1 ≤ A) (f : IntegralFamily n q 0 L ρ A F)
    (z : Fill F n q 0 (panelExponent A) D ρ x y u v)
    (hm : rows ρ x * cols ρ x ≤ m) :
    (q,u,v,rows ρ y,cols ρ y) ∈ choices (2*m) ∧ rows ρ y * cols ρ y ≤ 2*m := by
  obtain ⟨_,pu,pv⟩ := room_for_arrays ha z.arrays
  have hr : 0 < rows ρ y := side_pos _ _
  have hc : 0 < cols ρ y := side_pos _ _
  have px := f.fits.nonempty.trans_le (le_min_iff.mp f.fits.fits).1
  have py := f.fits.nonempty.trans_le (le_min_iff.mp f.fits.fits).2
  have vs : vol x ≤ (m:ℝ) := (vol_le ρ x).trans (by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr hm)
  have cap : rows ρ y * cols ρ y * (F.x*F.y)*(u*v) ≤ 2*m := by
    have sm : 1 + (2:ℝ)^(-(q:ℝ)) ≤ 2 := by
      have a := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2)
        (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) q))
      linarith
    have h := z.pad.trans (mul_le_mul vs sm (by positivity) (by positivity))
    rw [mul_comm (m:ℝ) 2] at h
    unfold rows cols
    exact_mod_cast h
  have uv := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hr hc) (Nat.mul_pos px py))).trans cap
  have sides := (Nat.le_mul_of_pos_right _ (Nat.mul_pos px py)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pu pv)).trans cap)
  have l := (Nat.le_mul_of_pos_right _ pv).trans uv
  have r := (Nat.le_mul_of_pos_left _ pu).trans uv
  have b : 2^q ≤ u := (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left q
    (panel_positive ha))).trans (le_min_iff.mp z.arrays).1
  exact ⟨choices_mem (b.trans l) l r ((Nat.le_mul_of_pos_right _ hc).trans sides)
    ((Nat.le_mul_of_pos_left _ hr).trans sides),sides⟩

end
end ThinMatmul.Cascade.Compile
