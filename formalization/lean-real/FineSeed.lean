import FineTrace

/-! Cropping the initial panel and bounding its rounded dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border.Fine
open Real
universe u
variable {K : Type u} [Field K] {n : ℕ} {δ ρ x y E ν c : ℝ}

abbrev size (x : ℝ) : ℕ := ⌈pow x⌉₊
theorem pos (x : ℝ) : 0 < pow x := by unfold pow; positivity
theorem mono {x y : ℝ} (h : x ≤ y) : pow x ≤ pow y :=
  rpow_le_rpow_of_exponent_le (by norm_num) h
theorem prod (x y : ℝ) : pow (x+y) = pow x * pow y :=
  Real.rpow_add (by norm_num) _ _
theorem npow (n : ℕ) : pow (n:ℝ) = (2:ℝ)^n := Real.rpow_natCast ..
theorem inverse (x : ℝ) : pow (-x) = (pow x)⁻¹ := Real.rpow_neg (by norm_num) _
theorem unit {x : ℝ} (h : 0 ≤ x) : 1 ≤ pow x := Real.one_le_rpow (by norm_num) h
theorem logs (x : ℝ) : logb 2 (pow x) = x := Real.logb_rpow (by norm_num) (by norm_num)
theorem small_power (hn : 0 < n) (h : x ≤ lg n) : size x ≤ n := by
  have e := mono h
  unfold pow lg at e
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at e
  exact Nat.ceil_le.mpr e
theorem side_pos (x : ℝ) : 0 < size x := Nat.ceil_pos.mpr (pos _)
theorem side_min (x : ℝ) : x ≤ lg (size x) :=
  (logs x).symm.le.trans (Real.logb_le_logb_of_le (by norm_num) (pos _) (Nat.le_ceil _))
theorem side_max (hx : 0 ≤ x) : lg (size x) ≤ x+1 := by
  have h : (size x:ℝ) ≤ pow (x+1) := by
    rw [prod,show pow 1=2 from Real.rpow_one _]
    linarith only [unit hx,(Nat.ceil_lt_add_one (pos x).le)]
  exact (logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (side_pos _)) h).trans_eq (logs _)
theorem side_near (h : pow (-x) ≤ ν) : (size x:ℝ) ≤ (1+ν)*pow x := by
  have u := mul_le_mul_of_nonneg_right h (pos x).le
  rw [← prod,neg_add_cancel,show pow 0=1 from Real.rpow_zero _] at u
  rw [add_mul,one_mul,add_comm]
  exact (Nat.ceil_lt_add_one (pos x).le).le.trans (by linarith)
theorem side_half (h : pow (-x) ≤ ν) (small : ν ≤ 1/8) : lg (size x) ≤ x+1/2 := by
  have e : 1+ν ≤ pow (1/2) := by
    have q : pow (1/2)*pow (1/2) = 2 := by
      rw [←prod,show (1:ℝ)/2+1/2=1 by norm_num];exact Real.rpow_one _
    nlinarith [pos (1/2)]
  have a := (side_near h).trans (mul_le_mul_of_nonneg_right e (pos x).le)
  rw [mul_comm,← prod] at a
  exact (logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (side_pos _)) a).trans_eq (logs _)

abbrev left (ρ y : ℝ) := 2*(1-ρ)*y
abbrev right (ρ y : ℝ) := 2*ρ*y
abbrev goal (ρ y : ℝ) := 2*ρ*(1-ρ)*y

theorem seed (h : Strip.Small K δ y E ν c) (hd : 0 < δ) (lo : δ≤ρ) (hi : ρ≤1-δ)
    (hc : 0<c) (cd : c≤δ) (hy : 1 ≤ y) (he : 0 ≤ E)
    (sl : pow (-(δ*y)) ≤ ν) (small : ν ≤ 1/8) :
    ∃ (V : Box) (r : ℕ), Ranked r (matrix K V) ∧ (r:ℝ) ≤ (1+ν)*pow (2*y) ∧
      Seed V ρ y E c ∧ V 1 = size (left ρ y) ∧ V 2 = size (right ρ y) := by
  have hy' : 0 < y := by linarith
  let a := left ρ y
  let b := right ρ y
  have al : δ*y ≤ a := mul_le_mul_of_nonneg_right (by linarith : δ ≤ 2*(1-ρ)) hy'.le
  have bl : δ*y ≤ b := mul_le_mul_of_nonneg_right (by linarith : δ ≤ 2*ρ) hy'.le
  have sum : a+b=2*y := by unfold a b left right;ring
  have au : a ≤ 3*y := by linarith [mul_pos hd hy']
  have bu : b ≤ 3*y := by linarith [mul_pos hd hy']
  obtain ⟨k,r,kp,rank,fee,width,harm⟩ := h a b al au bl bu
  have eq : a*b/(a+b) = goal ρ y := by
    rw [sum];unfold a b left right goal
    field_simp
  rw [eq] at harm
  rw [sum] at fee
  let w := max (c*y) (goal ρ y-E)
  have bound : w ≤ 3*y := by
    apply max_le
    · exact (mul_le_mul_of_nonneg_right cd hy'.le).trans (al.trans au)
    · unfold goal; nlinarith [mul_nonneg (sq_nonneg (ρ-1/2)) hy'.le]
  have z := max_le width harm
  let V : Box := ![size w,size a,size b]
  refine ⟨V,r,rank.transfer (crop K le_rfl le_rfl (small_power kp z)),fee,
    ⟨?_,?_,side_min a,side_min b,side_half ((mono (neg_le_neg bl)).trans sl) small,
    (le_max_right _ _).trans (side_min w)⟩,rfl,rfl⟩
  · intro i;fin_cases i <;> exact side_pos _
  intro i
  have s (v : ℝ) (low : c*y ≤ v) (up : v ≤ 3*y) :
      c*y ≤ lg (size v) ∧ lg (size v) ≤ 4*y :=
    ⟨low.trans (side_min v),(side_max ((mul_pos hc hy').le.trans low)).trans (by linarith)⟩
  have w' := mul_le_mul_of_nonneg_right cd hy'.le
  fin_cases i
  · exact s w (le_max_left ..) bound
  · exact s a (w'.trans al) au
  exact s b (w'.trans bl) bu

end ThinMatmul.Border.Fine
