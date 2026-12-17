import TiltPowered
import TiltWideFirst
import TiltPacked

/-! The common statement for both lists of Appendix H. The constants are
uniform on closed subintervals of the aspect parameter. -/
namespace ThinMatmul.BudgetTransfer
open Real ShortListScale IntegralList IntegerGates GroupedCopies GroupedRect.Combine
open SingleRun (Three)
open RunLoans (final)
noncomputable section
variable {n q M L C d t I x y k : ℕ} {A δ ρ : ℝ}

def extraFactor (n q M : ℕ) (A : ℝ) :=
  wideFactor n q M A * (if M = 0 then savingFactor n q else 1)

structure ListBound (n q M : ℕ) (A : ℝ) (F : Formula) : Prop where
  terms : (F.t:ℝ) ≤ area F.I F.x F.y * factor A q
  extra : (F.e:ℝ) ≤ area F.I F.x F.y * extraFactor n q M A
  networks : ∀ u v : ℕ, q ≤ u*v → ∃ G : Batch F.list u v,
    Plain G.first.gates ∧ Plain G.right.gates ∧ Plain G.decode.gates ∧
    (G.first.cost:ℝ) ≤ (u:ℝ)*v*area F.I F.x F.y*wideFactor n q M A ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ area F.I F.x F.y*factor A q

structure IntegralFamily (n q M L : ℕ) (ρ A : ℝ) (F : Formula) : Prop where
  valid : F.Valid
  fits : Fits F.I F.x F.y F.k
  copies : |logb 2 F.I - 2*L*q*scale n| ≤ A*q
  rows : |logb 2 F.x - 2*(1-ρ)*n*q| ≤ A*q
  cols : |logb 2 F.y - 2*ρ*n*q| ≤ A*q
  width : |logb 2 F.k - 2*ρ*(1-ρ)*(n+2*(M:ℝ))*q| ≤ A*q
  costs : ListBound n q M A F

theorem wide_zero : wideFactor n q 0 A = factor A (Φ n) := by simp [wideFactor,factor]

theorem list_small {F : Formula} (base : PlainCosts n q (finalCost C) F.list)
    (h : finalCost C ≤ A) : ListBound n q 0 A F := by
  have e := mul_le_mul_of_nonneg_left (raise_cost h q) (area_pos (I:=F.I) (x:=F.x) (y:=F.y))
  refine ⟨base.terms.trans e,?_,?_⟩
  · rw [extraFactor,wide_zero,ite_eq_left rfl,← mul_assoc]
    exact base.extra.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (raise_cost h _) area_pos) saving_pos)
  · intro u v room
    obtain ⟨G,b,r,o,c,w⟩ := base.networks u v room
    refine ⟨G,b,r,o,?_,w.trans e⟩
    rw [wide_zero]
    exact c.trans (mul_le_mul_of_nonneg_left (raise_cost h _)
      (mul_nonneg (by positivity) area_pos))

theorem list_wide {F : Formula}
    (base : WeightedCosts n q (finalCost C) (tiltMultiplier n q M C) (tiltMultiplier n q M C) F.list)
    (pos : 1 ≤ M) (h : finalCost C + wideAllowance C ≤ A) :
    ListBound n q M A F := by
  have g : 0 ≤ finalCost C := by
    have e := final_large C
    linarith [Nat.cast_nonneg (α:=ℝ) C]
  have f : finalCost C ≤ A := by
    unfold wideAllowance at h
    linarith [Nat.cast_nonneg (α:=ℝ) C]
  have u : factor (finalCost C) (Φ n) * tiltMultiplier n q M C ≤ wideFactor n q M A := by
    unfold factor tiltMultiplier wideFactor
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have sm : 0 ≤ (M:ℝ)*(q:ℝ)/n := by positivity
    linarith only [mul_nonneg g sm,mul_le_mul_of_nonneg_right h
      (add_nonneg (Nat.cast_nonneg (Φ n)) sm)]
  have e := mul_le_mul_of_nonneg_left (raise_cost f q) (area_pos (I:=F.I) (x:=F.x) (y:=F.y))
  refine ⟨base.terms.trans e,?_,?_⟩
  · rw [extraFactor,ite_eq_right (by omega : M ≠ 0),mul_one]
    exact base.extra.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left u area_pos)
  · intro v w room
    obtain ⟨G,b,r,o,c,t⟩ := base.networks v w room
    refine ⟨G,b,r,o,c.trans ?_,t.trans e⟩
    rw [mul_assoc, mul_comm (tiltMultiplier _ _ _ _)]
    exact mul_le_mul_of_nonneg_left u (mul_nonneg (by positivity) area_pos)

set_option maxRecDepth 4000 in
theorem compile_both (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hm : M^2 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (a : Three n d M)
    (h : SmallSeeds a I x y k C (C*n) (padLimit n d M C))
    (large : finalCost C + wideAllowance C ≤ A) :
    ∃ F : Formula, F.Valid ∧ F.I = I^t ∧ F.x = x^t ∧ F.y = y^t ∧ F.k = k^t ∧
      ListBound n q M A F := by
  by_cases z : M = 0
  · subst M
    obtain ⟨r,e,F,ok,b⟩ := compile_plain hn hc p s a h
    refine ⟨⟨_,_,_,_,r,e,F⟩,ok,rfl,rfl,rfl,rfl,list_small b ?_⟩
    unfold wideAllowance at large
    linarith [Nat.cast_nonneg (α:=ℝ) C]
  · rw [padLimit,ite_eq_right z] at h
    obtain ⟨r,e,F,ok,b⟩ := assemble_wide hn hm p s a h (by
      intro m v small
      have res := v.wide_first hn hm (Nat.pos_of_ne_zero z) p small
      exact ⟨(res 1 1).1,fun u w => (res u w).2⟩)
    exact ⟨⟨_,_,_,_,r,e,F⟩,ok,rfl,rfl,rfl,rfl,list_wide b (by omega) large⟩

def AllLists (δ : ℝ) (L : ℕ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : ℝ, δ ≤ ρ → ρ ≤ 1-δ →
    ∀ M : ℕ, M^2 ≤ n → ∀ q : ℕ, Φ n ≤ q → ∃ F : Formula, IntegralFamily n q M L ρ A F

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem all_lists_of_rows (hδ : 0 < δ) (hk : 10504 ≤ L)
    (source : AdaptiveConstruction δ L C) : AllLists δ L := by
  obtain ⟨N,provide⟩ := source
  let A : ℝ := max (6*L+4:ℝ) (finalCost C + wideAllowance C)
  have ha : 6*(L:ℝ)+4 ≤ A := le_max_left _ _
  have large : finalCost C + wideAllowance C ≤ A := le_max_right _ _
  refine ⟨A,by linarith [Nat.cast_nonneg (α:=ℝ) L],max N (max 513 (2*(3*C+2+1))),?_⟩
  intro n hn ρ lo hi M hm q hq
  have ge : 513 ≤ n := by omega
  have p := parameters ge hq
  obtain ⟨a,dims,fit,seed⟩ := provide n (by omega) ρ lo hi ge M hm _ p.shapes.1 (roots p).2
  obtain ⟨F,ok,ei,ex,ey,ek,bill⟩ := compile_both ge (by omega) hm p fit a seed large
  have e := tilt_copies hm ge hk p a
  obtain ⟨x,y,w⟩ := dims.asymmetric (hδ.le.trans lo) (by linarith) hm ge p
  have up := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) q)
  refine ⟨F,ok,?_,?_,?_,?_,?_,bill⟩
  · rw [ei,ex,ey,ek]
    exact ⟨pow_pos fit.copies _,pow_pos fit.nonempty _,le_min
      (Nat.pow_le_pow_left (le_min_iff.mp fit.fits).1 _) (Nat.pow_le_pow_left (le_min_iff.mp fit.fits).2 _)⟩
  · rw [ei,Nat.cast_pow]
    exact e.2.2.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity))
  · rw [ex]; exact x.trans up
  · rw [ey]; exact y.trans up
  · rw [ek]; exact w.trans up

end
end ThinMatmul.BudgetTransfer
