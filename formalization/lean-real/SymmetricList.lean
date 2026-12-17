import PlainTransfer
import ExactCopies

/-!
# Symmetric case of the integral short list

Use the actual number of surviving copies of a three-run trace.
Both sides of every logarithmic estimate are retained. The only
formula-level input is a one-factor construction with sparse legs
at the reserved transform orders.
-/
namespace ThinMatmul.BudgetTransfer
open Real ShortListScale SingleRun
noncomputable section
universe u
variable {K n q t d C I x y k : ℕ} {A β : ℝ}

/-- Two-sided dimensions for the three remaining dots. -/
structure Dots (n q x y k : ℕ) (A : ℝ) : Prop where
  xp : 0 < x
  yp : 0 < y
  kp : 0 < k
  rows : |logb 2 x - n*(q:ℝ)| ≤ A*q
  cols : |logb 2 y - n*(q:ℝ)| ≤ A*q
  width : |logb 2 k - n*(q:ℝ)/2| ≤ A*q

theorem Dots.fit_side {z : ℕ} (hc : 2*(3*C+2+1) ≤ n)
    (hz : 0 < z) (hk : 0 < k)
    (side : |logb 2 z - n*(d:ℝ)| ≤ (C:ℝ)*d)
    (width : |logb 2 k - n*(d:ℝ)/2| ≤ (C:ℝ)*d) : k ≤ z := by
  have le : 4*(C:ℝ) ≤ n := by exact_mod_cast (show 4*C ≤ n by omega)
  have h : logb 2 k ≤ logb 2 z := by
    linarith [(abs_le.mp side).1,(abs_le.mp width).2,
      mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) d)]
  exact_mod_cast (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp h

private theorem side_power {z : ℕ} {w : ℝ} (p : WideList.Parameters n (Φ n) q t d)
    (limit : 3*(C:ℝ)+2 ≤ A) (lo : 0 ≤ w) (hi : w ≤ n) (side : |logb 2 z - w*d| ≤ (C:ℝ)*d) :
    |logb 2 ((z^t:ℕ):ℝ) - w*q| ≤ A * q := by
  obtain ⟨_,_,lower,upper,many,_⟩ := p.shapes
  have l : (q:ℝ) ≤ (d:ℝ)*t := by exact_mod_cast lower
  have u : (d:ℝ)*t ≤ q+(t:ℝ) := by exact_mod_cast upper.le
  have tn : (t:ℝ)*n ≤ 2*q := by exact_mod_cast many
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from p.positive.1)
  have dt : (d:ℝ)*t ≤ 3*q := by
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) t) one]
  have cost := mul_le_mul_of_nonneg_left dt (Nat.cast_nonneg (α:=ℝ) C)
  have fee := mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg (α:=ℝ) q)
  have bottom := mul_le_mul_of_nonneg_left l lo
  have top := mul_le_mul_of_nonneg_left u lo
  have cap := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) t)
  rw [Nat.cast_pow,logb_pow,abs_le]
  obtain ⟨a,b⟩ := abs_le.mp side
  constructor
  · linarith only [fee,cost,bottom,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg t),
      Nat.cast_nonneg (α:=ℝ) q]
  · linarith only [fee,cost,top,cap,tn,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg t)]

theorem Dots.power_to (p : WideList.Parameters n (Φ n) q t d)
    (s : Dots n d x y k C) (limit : 3*(C:ℝ)+2 ≤ A) : Dots n q (x^t) (y^t) (k^t) A := by
  refine ⟨pow_pos s.xp _,pow_pos s.yp _,pow_pos s.kp _,
    side_power p limit (by positivity) le_rfl s.rows,side_power p limit (by positivity) le_rfl s.cols,?_⟩
  rw [show n*(q:ℝ)/2 = (n:ℝ)/2*q by ring]
  have h := s.width
  rw [show n*(d:ℝ)/2 = (n:ℝ)/2*d by ring] at h
  exact side_power p limit (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) h

theorem Dots.power (p : WideList.Parameters n (Φ n) q t d)
    (s : Dots n d x y k C) : Dots n q (x^t) (y^t) (k^t) (finalCost C) :=
  s.power_to p (final_large C)

/-- At scale d the copy count is determined by the trace. The other
dimensions must be common to the choices of excluded prime. -/
def ConstructionAt (weight : ℕ → ℕ → ℕ) : Prop :=
  ∃ K C start : ℕ, 10504 ≤ K ∧ 2*K ≤ C ∧
    ∀ n ≥ start, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∃ (x y k : ℕ) (chooseZ : Dyadic.Pair → Bool),
      let a := traces hn d chooseZ
      Dots n d x y k C ∧ SmallSeeds a (actualCopies K a) x y k C (weight n C)

/-- The stopping argument uses this linear allowance for the sum of
grade parameters multiplied by the logarithmic scale. -/
def Construction : Prop := ConstructionAt (fun n C => C*n)

/-- D.3 for equal long sides and zero tilt, from packing and the graded circuit.
The existential quantifier over the formula precedes the batch size. -/
theorem symmetric (h : Construction) :
    ∃ (K : ℕ) (A : ℝ) (start : ℕ), 0 < K ∧ 0 ≤ A ∧
      ∀ n ≥ start, ∀ q ≥ Φ n, ∃ F : Formula, F.Valid ∧
        Shape n q F.I F.x F.y F.k A ∧ Dots n q F.x F.y F.k A ∧
        |logb 2 F.I - 2*K*q*scale n| ≤ A*q ∧ PlainCosts n q A F.list := by
  obtain ⟨K,C,start,hk,hc,make⟩ := h
  refine ⟨K,finalCost C,max start (max 513 (2*(3*C+2+1))),by omega,
    le_trans (by positivity) (final_large C),?_⟩
  intro n hn q hq
  have ge : 513 ≤ n := by omega
  have lim : 2*(3*C+2+1) ≤ n := by omega
  have p := parameters ge hq
  obtain ⟨x,y,k,z,s,seed⟩ := make n (by omega) ge _ p.shapes.1 p.shapes.2.1
  let a := traces ge (depth n q) z
  obtain ⟨pos,up,err⟩ := exact_copies_sharp ge hk p a
  have le : 2*(K:ℝ) ≤ C := by exact_mod_cast hc
  have shape : Shape n (depth n q) (actualCopies K a) x y k C := by
    refine ⟨pos,s.kp,le_min (Dots.fit_side lim s.xp s.kp s.rows s.width)
      (Dots.fit_side lim s.yp s.kp s.cols s.width),up.trans ?_,?_,?_,?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity))
        (zero_le_one.trans (scale_one ge))
    · linarith [(abs_le.mp s.rows).2]
    · linarith [(abs_le.mp s.cols).2]
    · linarith [(abs_le.mp s.width).1]
  obtain ⟨r,e,F,ok,b⟩ := compile_plain ge lim p shape.toFits a seed
  refine ⟨⟨_,_,_,_,r,e,F⟩,ok,(powered ge p (Nat.cast_nonneg _) shape).raise (final_large C),
    s.power p,?_,b⟩
  dsimp only
  rw [Nat.cast_pow]
  exact err.trans (mul_le_mul_of_nonneg_right
    (by linarith [final_large C,Nat.cast_nonneg (α:=ℝ) C]) (Nat.cast_nonneg q))

theorem symmetric_budgets (h : Construction) : IntegralBudgets := by
  obtain ⟨_,A,start,_,ha,choose⟩ := symmetric h
  refine ⟨A,start,ha,fun n hn q hq => ?_⟩
  obtain ⟨F,ok,s,_,_,cost⟩ := choose n hn q hq
  exact make_budget F.list ok s cost.costs

theorem symmetric_fixed (h : Construction) (h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (ξ : ℝ) (W R : ℕ), 0 < ξ ∧ ∀ (L : Type u) [Field L] (N : ℕ), 2 ≤ N →
      ∃ p : GroupedWidth.Program L N ⌊(N:ℝ)^β⌋₊, p.Correct ∧ p.work ≤ W*N^2 ∧
        (p.products:ℝ) ≤ (N:ℝ)^2*(1+R*(N:ℝ)^(-ξ)) :=
  ShortGrouping.fixed_width (symmetric_budgets h) h₀ hβ

end
end ThinMatmul.BudgetTransfer
