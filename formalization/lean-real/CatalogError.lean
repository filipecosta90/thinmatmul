import CatalogGrid

/-! A displacement of 1/n changes the three size estimates by at
most 2q bits, including the quadratic estimate for the short side. -/
namespace ThinMatmul.BudgetTransfer.Grid
open ShortListScale Real
variable {n q L : ℕ} {A ρ σ : ℝ} {F : Formula}

theorem error (hn : 0 < n) (near : |σ-ρ| ≤ 1/n) :
    |2*(σ-ρ)*n*q| ≤ 2*(q:ℝ) := by
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := (le_div_iff₀ (by positivity : 0<(n:ℝ))).mp near
  linarith

theorem rebase (hn : 0 < n) (near : |σ-ρ| ≤ 1/n)
    (hl : 0 ≤ ρ) (hu : ρ ≤ 1) (sl : 0 ≤ σ) (su : σ ≤ 1)
    (f : IntegralFamily n q 0 L σ A F) :
    IntegralFamily n q 0 L ρ (A+2) F := by
  have h := error (q:=q) hn near
  have g : |1-σ-ρ| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have w := mul_le_mul h g (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_one] at w
  have move {x y : ℝ} (a : |x| ≤ A*q) (b : |y| ≤ 2*(q:ℝ)) : |x+y| ≤ (A+2)*q := by
    rw [add_mul]
    exact (abs_add_le x y).trans (add_le_add a b)
  have hA : A ≤ A+2 := by linarith
  refine ⟨f.valid,f.fits,f.copies.trans (mul_le_mul_of_nonneg_right hA (by positivity)),?_,?_,?_,?_⟩
  · convert move f.rows ((abs_neg _).le.trans h) using 2
    ring
  · convert move f.cols h using 2
    ring
  · convert move f.width w using 2
    push_cast
    ring
  have ar := area_pos (I:=F.I) (x:=F.x) (y:=F.y)
  have rise := mul_le_mul_of_nonneg_left (raise_cost hA q) ar
  have step : wideFactor n q 0 A ≤ wideFactor n q 0 (A+2) := by
    rw [wide_zero,wide_zero]
    exact raise_cost hA _
  refine ⟨f.costs.terms.trans rise,?_,?_⟩
  · simp only [extraFactor,ite_true,← mul_assoc]
    have h := f.costs.extra
    simp only [extraFactor,ite_true,← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step ar) saving_pos)
  intro u v hv
  obtain ⟨G,a,b,c,x,y⟩ := f.costs.networks u v hv
  exact ⟨G,a,b,c,x.trans (mul_le_mul_of_nonneg_left step (mul_nonneg (by positivity) ar)),y.trans rise⟩

end ThinMatmul.BudgetTransfer.Grid
