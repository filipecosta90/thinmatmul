import GapScale

/-! At a scale below the desired one, a fixed tilt recovers the
missing columns. The product budget there follows from total work. -/
namespace ThinMatmul.Cascade
open Real BudgetTransfer ShortListScale
noncomputable section
variable {ε x ρ A E K Y δ : ℝ} {n q c M : ℕ}

def columns (ρ x ε : ℝ) := ⌊(2:ℝ)^((κ ρ-ε)*x)⌋₊

def Below (ρ x ε K E : ℝ) :=
  ∃ Q : Rect ρ x (columns ρ x ε), Q.Correct ∧ Cost Q ((2:ℝ)^E) ((2:ℝ)^(-(ε^3/K)*x))

theorem crop_columns (pos : 0 < c) (wide : (κ ρ - ε)*x ≤ logb 2 (c:ℝ)) :
    columns ρ x ε ≤ c := by
  have h := (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by positivity : 0 < (c:ℝ))).mp wide
  exact (Nat.cast_le (α:=ℝ)).mp ((Nat.floor_le (by positivity)).trans h)

theorem from_work {P : Rect ρ x c} (ok : P.Correct) (cap : columns ρ x ε ≤ c)
    (work : (P.work:ℝ) ≤ vol x*(2:ℝ)^Y) (hs : 0 ≤ ε^3/K*x) (room : Y + ε^3/K*x ≤ E) :
    Below ρ x ε K E := by
  obtain ⟨Q,v,p,w⟩ := Straight.Bilinear.crop ok le_rfl le_rfl cap
  have pos : 0 ≤ vol x := by unfold vol; positivity
  have eq : (P.products:ℝ) ≤ P.work := by
    exact_mod_cast (show P.products ≤ P.work by unfold Straight.Bilinear.work; omega)
  refine ⟨Q,v,⟨?_,?_⟩⟩
  · apply ((Nat.cast_le.mpr w).trans work).trans
    apply mul_le_mul_of_nonneg_left _ pos
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [room,hs]
  · rw [p]
    apply (eq.trans work).trans
    apply mul_le_mul_of_nonneg_left _ pos
    rw [← rpow_add (by norm_num : (0:ℝ) < 2)]
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : Y ≤ E + -(ε^3/K)*x)).trans (le_add_of_nonneg_left zero_le_one)

private theorem side_cap {p : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    (side p x:ℝ) ≤ 2*(2:ℝ)^(p*x) := by
  have l := Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^(p*x) by positivity)
  unfold side
  linarith only [l,one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (mul_nonneg hp hx)]

theorem small_direct (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (he : 0 < ε) (hx : 0 ≤ x)
    (hs : 0 ≤ ε^3/K*x) (room : 3+x+ε^3/K*x ≤ E) : Below ρ x ε K E := by
  obtain ⟨P,v,_,w⟩ := Straight.direct (side (2*(1-ρ)) x) (side (2*ρ) x) (columns ρ x ε)
  apply from_work v le_rfl _ hs room
  have col : (columns ρ x ε:ℝ) ≤ (2:ℝ)^x := by
    apply (Nat.floor_le (by positivity)).trans
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_of_le_one_left hx (by unfold κ; nlinarith [sq_nonneg (ρ-1/2)])
  have left := side_cap (by linarith : 0 ≤ 2*(1-ρ)) hx
  have right := side_cap (by linarith : 0 ≤ 2*ρ) hx
  have a := (Nat.cast_le (α:=ℝ)).mpr w
  push_cast at a
  apply a.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul left col (Nat.cast_nonneg _) (by positivity)) right
    (Nat.cast_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans
  have ev : vol x = (2:ℝ)^(2*(1-ρ)*x)*(2:ℝ)^(2*ρ*x) := by
    rw [vol,← rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [ev,Real.rpow_add (by norm_num : (0:ℝ)<2) 3 x]
  norm_num
  exact le_of_eq (by ring)

theorem margin_cost (ha : 1 ≤ A) (hx : 0 ≤ x) (hn : 0 < n) (hu : (q:ℝ) ≤ x/n)
    (enough : A ≤ ε*n) (room : A*Φ n ≤ E) (save : ε^3/K*x ≤ (q:ℝ)/n^2)
    {P : Rect ρ x c} (pos : 0 < c) (ok : P.Correct)
    (cost : Cost P (wideFactor n q 0 A) (discount n q 0))
    (gain : κ ρ*x+2*κ ρ*(0:ℕ)*q - A*q ≤ logb 2 (c:ℝ)) : Below ρ x ε K E := by
  simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at gain
  have w : A*q ≤ ε*x := by
    have b := mul_le_mul_of_nonneg_left hu (zero_le_one.trans ha)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<n)] at b -- compare the cap
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<n)
    linarith only [b,mul_le_mul_of_nonneg_right enough hx]
  obtain ⟨Q,v,p,l⟩ := Straight.Bilinear.crop ok le_rfl le_rfl
    (crop_columns (ρ:=ρ) (x:=x) (ε:=ε) pos (by linarith))
  rw [wide_zero,discount,ite_eq_left rfl] at cost
  have result := enlarge cost (show 0 ≤ (2:ℝ)^E by positivity) saving_pos
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) room)
    (show savingFactor n q ≤ (2:ℝ)^(-(ε^3/K)*x) from
      rpow_le_rpow_of_exponent_le (by norm_num) (by rw [neg_div,neg_mul]; exact neg_le_neg save))
  exact ⟨Q,v,⟨(Nat.cast_le.mpr l).trans result.work,by rw [p]; exact result.products⟩⟩

end
end ThinMatmul.Cascade
