import TiltLedger
import CatalogError

/-! A displacement of 1/n costs at most 6q bits even at positive
tilt. The underlying formula and the actual batch program stay fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5100
namespace ThinMatmul.BudgetTransfer
open Real ShortListScale
variable {n q M L t u v : ℕ} {A B ρ σ : ℝ} {j : Fin (n+1)} {F : Formula}

theorem tilt_raise (h : A ≤ B) : wideFactor n q M A ≤ wideFactor n q M B := by
  unfold wideFactor
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))

theorem ListBound.relax (g : ListBound n q M A F) (h : A ≤ B) : ListBound n q M B F := by
  have ar := area_pos (I:=F.I) (x:=F.x) (y:=F.y)
  have right := mul_le_mul_of_nonneg_left (raise_cost h q) ar
  refine ⟨g.terms.trans right, g.extra.trans (mul_le_mul_of_nonneg_left ?_ ar), ?_⟩
  · unfold extraFactor
    exact mul_le_mul_of_nonneg_right (tilt_raise h)
      (by split; exact saving_pos; exact zero_le_one)
  · intro u v hu
    obtain ⟨x,a,b,c,y,z⟩ := g.networks u v hu
    exact ⟨x,a,b,c,y.trans (mul_le_mul_of_nonneg_left (tilt_raise h)
      (mul_nonneg (by positivity) ar)),z.trans right⟩

theorem IntegralFamily.relax (g : IntegralFamily n q M L ρ A F) (h : A ≤ B) :
    IntegralFamily n q M L ρ B F := by
  have hq := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) q)
  exact ⟨g.valid,g.fits,g.copies.trans hq,g.rows.trans hq,g.cols.trans hq,
    g.width.trans hq,g.costs.relax h⟩

@[macro_inline] def Tilting.relabel (g : Tilting n q M L σ A) (h : A ≤ B)
    (f : IntegralFamily n q M L ρ B g.F) : Tilting n q M L ρ B where
  F := g.F
  valid := f
  batch u v room :=
    let b := g.batch u v room
    ⟨b.val,by
      obtain ⟨c,d,e,x,y⟩ := b.property
      have ar := area_pos (I:=g.F.I) (x:=g.F.x) (y:=g.F.y)
      exact ⟨c,d,e,x.trans (mul_le_mul_of_nonneg_left (tilt_raise h)
        (mul_nonneg (by positivity) ar)),y.trans (mul_le_mul_of_nonneg_left (raise_cost h q) ar)⟩⟩

@[macro_inline] def Tilting.relax (g : Tilting n q M L ρ A) (e : A ≤ B) : Tilting n q M L ρ B :=
  g.relabel e (g.valid.relax e)

@[macro_inline] def Realized.relax (g : Realized n q L ρ A) (e : A ≤ B) : Realized n q L ρ B :=
  let x := g.tilting.relax e
  ⟨x.F,x.valid,x.batch⟩

theorem Grid.tilt_error (hn : 0 < n) (hM : M^2 ≤ n) (close : |σ-ρ| ≤ 1/n)
    (hρ : 0 ≤ ρ) (hi : ρ ≤ 1) (hσ : 0 ≤ σ) (hs : σ ≤ 1) :
    |2*(σ-ρ)*(n+2*(M:ℝ))*q*(1-σ-ρ)| ≤ 6*(q:ℝ) := by
  have step : M ≤ n := (le_trans (by nlinarith : M ≤ M^2) hM)
  have le : (M:ℝ) ≤ (n:ℝ) := by exact_mod_cast step
  have g : |1-σ-ρ| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have e : |σ-ρ| * (n+2*(M:ℝ)) ≤ 3 := by
    have a := mul_le_mul close (show (n:ℝ)+2*M ≤ 3*n by linarith)
      (by positivity) (by positivity)
    exact a.trans_eq (by field_simp)
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+2*M),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),mul_assoc (2:ℝ) |σ-ρ|]
  calc
    _ ≤ (2:ℝ)*3*q*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num)) (by positivity))
      g (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem IntegralFamily.tilt_shift (g : IntegralFamily n q M L σ A F)
    (hn : 0<n) (hM : M^2 ≤ n) (hρ : 0 ≤ ρ) (hi : ρ ≤ 1) (hσ : 0 ≤ σ) (hs : σ ≤ 1)
    (close : |σ - ρ| ≤ 1/n) : IntegralFamily n q M L ρ (A+6) F := by
  have h := (Grid.error (q:=q) hn close).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 6) (by positivity))
  have w := Grid.tilt_error (q:=q) hn hM close hρ hi hσ hs
  have move {x y : ℝ} (a : |x| ≤ A*q) (b : |y| ≤ 6*(q:ℝ)) : |x+y| ≤ (A+6)*q := by
    rw [add_mul]; exact (abs_add_le x y).trans (add_le_add a b)
  have ha : A ≤ A+6 := by linarith
  refine ⟨g.valid,g.fits,g.copies.trans (mul_le_mul_of_nonneg_right ha (by positivity)),?_,?_,?_,
    g.costs.relax ha⟩
  · convert move g.rows ((abs_neg _).le.trans h) using 2
    ring
  · convert move g.cols h using 2
    ring
  · convert move g.width w using 2
    ring

theorem Grid.point_unit (hn : 0<n) (j : Fin (n+1)) : 0 ≤ point n j ∧ point n j ≤ 1 := by
  have h : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  unfold point
  exact ⟨by positivity,(div_le_one (by positivity : 0 < (n:ℝ))).mpr h⟩

@[macro_inline] def Tilting.shift (g : Tilting n q M L (Grid.point n j) A) (hn : 0<n) (hM : M^2 ≤ n)
    (hρ : 0 ≤ ρ) (hi : ρ ≤ 1) (close : |Grid.point n j - ρ| ≤ 1/n) :
    Tilting n q M L ρ (A+6) :=
  g.relabel (by linarith) (g.valid.tilt_shift hn hM hρ hi (Grid.point_unit hn j).1
    (Grid.point_unit hn j).2 close)
end ThinMatmul.BudgetTransfer
