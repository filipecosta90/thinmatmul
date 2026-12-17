import CascadeStep
import TiltFillSides
import TiltCascade

/-! The last level needs just one column. Each earlier level pays its
own panels from the preceding list and keeps the width of its child. -/
namespace ThinMatmul.Cascade
open Real BudgetTransfer ShortListScale
noncomputable section
variable {ρ δ A C D x y : ℝ} {n q M c L : ℕ}

/-- All costs refer to an explicit signed program. -/
def Result (d : ℕ) (ρ x : ℝ) (n q M : ℕ) (A loss : ℝ) :=
  ∃ c : ℕ, 0 < c ∧ ∃ plan : Instructions ρ x c d,
    Cost plan.emit.P (wideFactor n q M (A+42)) (discount n q M) ∧
    κ ρ*x + 2*κ ρ*M*q - loss ≤ logb 2 c

def Child (d : ℕ) (ρ y : ℝ) (n q : ℕ) (loss : ℝ) :=
  ∃ c : ℕ, 0 < c ∧ ∃ plan : Instructions ρ y c d,
    Cost plan.emit.P (factor 1 (Φ n)) (savingFactor n q) ∧ κ ρ*y - loss ≤ logb 2 c

structure Level (A C ρ x : ℝ) (n M q : ℕ) (y : ℝ) : Prop where
  scale : Scale C n
  many : (Φ n:ℝ) ≤ q
  low : x/(2*n) ≤ q
  high : (q:ℝ) ≤ x/n
  small : (q:ℝ)*ShortListScale.scale n ≤ y
  big : y ≤ C*q*ShortListScale.scale n
  carry : ∀ {d} E, Child d ρ y n q E → Result (d+1) ρ x n q M A (E+C*q)

theorem make_level {F : Formula} {u v : ℕ} (hn : 513 ≤ n) (ha : 1 ≤ A) (hd : D ≤ C)
    (f : IntegralFamily n q M L ρ A F) (z : Fill F n q M (panelExponent A) D ρ x y u v)
    (large : Scale C n) (many : Φ n ≤ q) (low : x/(2*n) ≤ q) (high : (q:ℝ) ≤ x/n) :
    Level A C ρ x n M q y := by
  have sc := zero_le_one.trans (scale_one hn)
  refine ⟨large,by exact_mod_cast many,low,high,z.small,z.big.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) sc
  · rintro d E ⟨k,pos,P,cost,wide⟩
    obtain ⟨Q,bill⟩ := step hn ha f z P pos cost
    have kp := f.fits.nonempty
    refine ⟨_,Nat.mul_pos pos kp,Q,bill,?_⟩
    rw [Nat.cast_mul,Real.logb_mul (by positivity) (by positivity)]
    linarith only [wide,z.width,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) q)]

theorem Level.room (a : Level A C ρ x n M q y) : 3*(s n:ℝ)*Φ (s n) ≤ y :=
  a.scale.room a.many a.small

theorem Level.next {r : ℕ} {z : ℝ} (a : Level A C ρ x n M q y)
    (b : Level A C ρ y (s n) 0 r z) :
    (r:ℝ) ≤ q ∧ C*q/(n:ℝ)^2 ≤ (r:ℝ)/(s n:ℝ)^2 :=
  a.scale.next a.many a.small a.big b.low b.high

theorem Level.down {d : ℕ} {r : ℕ} {z E : ℝ} (a : Level A C ρ x n M q y)
    (b : Level A C ρ y (s n) 0 r z) (hc : A+42 ≤ C) (one : 1 ≤ C)
    (h : Result d ρ y (s n) r 0 A E) : Child d ρ y n q E := by
  obtain ⟨k,hk,P,cost,width⟩ := h
  rw [wide_zero,discount,ite_eq_left rfl] at cost
  simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at width
  refine ⟨k,hk,P,enlarge cost nonneg saving_pos ?_ ?_,width⟩
  · unfold factor
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans a.scale.shrink
  · unfold savingFactor
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) q) one)
      (sq_nonneg (n:ℝ))).trans (a.next b).2

theorem Level.terminal (a : Level A C ρ x n M q y)
    (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (enough : 2 ≤ δ*C) (hn : 513 ≤ n) :
    Child 0 ρ y n q y := by
  have ge : 1 ≤ (q:ℝ) :=
    le_trans (by exact_mod_cast (phi_bounds hn).1 : (1:ℝ) ≤ Φ n) a.many
  have bound : δ*C*q ≤ δ*y := by
    rw [mul_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left a.scale.weight (Nat.cast_nonneg _)).trans a.small) hd.le
  have cover := vol_up (q:=q) (x:=y) hd lo hi (by
    linarith only [ge,bound,mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (α:=ℝ) q)])
  let P := Straight.Script.vector (side (2*(1-ρ)) y) (side (2*ρ) y)
  obtain ⟨prod,work⟩ := Straight.Script.vector_spec (side (2*(1-ρ)) y) (side (2*ρ) y)
  have cost : (20:ℝ) ≤ factor 1 (Φ n) := by
    have lb : 5 ≤ Φ n := by
      exact (show 5 ≤ n by omega).trans (Nat.le_mul_of_pos_right _ (by
        unfold BlockVariance.sigma
        exact Nat.mul_pos (Population.mesh_size (by omega)).1 (Population.ell_pos _)))
    rw [factor,one_mul,rpow_natCast]
    exact (by norm_num : (20:ℝ) ≤ 2^5).trans (pow_le_pow_right₀ (by norm_num) lb)
  have sv := discount_bound (q:=q) (M:=0) (show 0 < n by omega)
  simp only [discount,ite_eq_left] at sv
  have pos : 0 ≤ vol y := by unfold vol; positivity
  refine ⟨1,by decide,P,⟨?_,?_⟩,?_⟩
  · have wh := (Nat.cast_le (α:=ℝ)).mpr work
    push_cast at wh
    refine wh.trans ((mul_le_mul_of_nonneg_left cover (by norm_num : (0:ℝ) ≤ 10)).trans ?_)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ pos
    linarith only [sv,cost]
  · rw [prod,Nat.cast_mul]
    exact cover.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (sv.1.trans (le_mul_of_one_le_left saving_pos (by linarith only [cost]))) _) pos)
  · rw [Nat.cast_one,logb_one,sub_nonpos]
    have yp := (show (0:ℝ) ≤ q * ShortListScale.scale n from mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans (scale_one hn))).trans a.small
    exact mul_le_of_le_one_left yp (by unfold κ; nlinarith [sq_nonneg (ρ-1/2)])

end
end ThinMatmul.Cascade
