import RunTicket
import TiltTrace
import Adaptive

/-! The same three intervals finance every positive aspect ratio. -/
namespace ThinMatmul.RunLoans
open Real SingleRun
open Population (r ell)
noncomputable section
variable {n d s J E K L D M : ℕ} {ρ : ℝ}

private theorem fund_coverage {a b : ℕ} (h : b*(D*L) ≤ a*n) (hρ : 1 ≤ D*ρ) :
    (L:ℝ)*b ≤ ρ*n*a := by
  have e : (b:ℝ)*(D*L) ≤ (a:ℝ)*n := by exact_mod_cast h
  have pos : (0:ℝ) ≤ ρ := by
    by_contra! neg
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) D) neg.le]
  linarith only [mul_le_mul_of_nonneg_right e pos,
    mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ (L:ℝ)*b)]

theorem tilted_runs {P : Plan} (h : Good P J E n d ρ) (hn : 8 ≤ n) (hd : n*r n*ell n ≤ d)
    (nd : n ≤ d) (tiny : (4*(D*loan J n))^3 ≤ n^2) (hk : 3*margin E+1 ≤ K)
    (hρ : 1 ≤ D*ρ) :
    P.financed J K n d ∧ 0 < P.final J K n d ∧
    |logb 2 (P.final J K n d:ℝ) - 2*ρ*n*d| ≤ (K+3*(margin E:ℝ))*d := by
  obtain ⟨a,b,c⟩ := loans hn nd tiny
  have init : (loan J n:ℝ)*(first n d) ≤ d := by
    have dp : 1 ≤ D := by
      by_contra! z
      have ze : D = 0 := by omega
      norm_num [ze] at hρ
    rw [mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ dp)).trans a
  have nonneg : 0 ≤ ρ := by
    by_contra! neg
    exact (not_le.mpr (by norm_num : (0:ℝ) < 1))
      (hρ.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg.le))
  have mid := fund_coverage b hρ
  have fin := fund_coverage c hρ
  have big : 3*(margin E:ℝ)+1 ≤ K := by exact_mod_cast hk
  have dd := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) d)
  have cost : 0 ≤ (margin E:ℝ)*d := by positivity
  have gain : 0 ≤ ρ*n*(first n d:ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have sum := (partition hn nd).total
  have x : (loan J n:ℝ)*(first n d) + (margin E:ℝ)*d ≤ logb 2 ((2^(K*d):ℕ):ℝ) := by
    rw [capital]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨pa,ha,ea⟩ := h.a.run hd (by omega) (by positivity) x
  rw [capital] at ea
  change |logb 2 (P.one J K n d:ℝ) - (K:ℝ)*d - _| ≤ _ at ea
  have y : (loan J n:ℝ)*(second n d) + (margin E:ℝ)*d ≤ logb 2 (P.one J K n d:ℝ) := by
    linarith only [mid,(abs_le.mp ea).1,dd,cost,Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨pb,hb,eb⟩ := h.b.run hd (by omega) ha y
  change |logb 2 (P.two J K n d:ℝ) - logb 2 (P.one J K n d:ℝ) - _| ≤ _ at eb
  have z : (loan J n:ℝ)*(last n d) + (margin E:ℝ)*d ≤ logb 2 (P.two J K n d:ℝ) := by
    linarith only [fin,(abs_le.mp ea).1,(abs_le.mp eb).1,dd,gain,Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨pc,hc,ec⟩ := h.c.run hd (by omega) hb z
  change |logb 2 (P.final J K n d:ℝ) - logb 2 (P.two J K n d:ℝ) - _| ≤ _ at ec
  refine ⟨⟨pa,pb,pc⟩,hc,?_⟩
  have sumR : (first n d:ℝ)+second n d+last n d = 2*(d:ℝ) := by exact_mod_cast sum
  rw [abs_le]
  have a' := abs_le.mp ea
  have b' := abs_le.mp eb
  have c' := abs_le.mp ec
  constructor <;> linarith only [a',b',c',congrArg (fun w => ρ*n*w) sumR,
    show 0 ≤ (K:ℝ)*d by positivity]


/-- One positive lower bound suffices on every tilt, including zero. -/
theorem aspect (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    ∃ D : ℕ, ∀ n M (j : Fin 3), 1 ≤ D * TiltGains.rate ρ n M j := by
  have p : 0 < ρ*(1-ρ) := mul_pos h₀ (by linarith)
  obtain ⟨D,hD⟩ := exists_nat_ge (1 / (ρ*(1-ρ)))
  refine ⟨D,fun n M j => (div_le_iff₀ p).mp hD |>.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold TiltGains.rate
  split
  · rw [mul_assoc (1 + _)]
    exact le_mul_of_one_le_left p.le (by exact le_add_of_nonneg_right (by positivity))
  · split
    · exact mul_le_of_le_one_left (by linarith) h₁.le
    · exact mul_le_of_le_one_right h₀.le (by linarith)

structure DimensionsAt (ρ : ℝ) (K : ℕ) (a : Three n d M) : Prop where
  pos : ∀ i, 0 < final K a i
  estimate : ∀ i, |logb 2 (final K a i) - 2*TiltGains.rate ρ n M i*n*d| ≤ 2*(K:ℝ)*d

theorem DimensionsAt.area {a : Three n d M} (h : DimensionsAt ρ K a) :
    AreaDots n d (final K a 1) (final K a 2) (final K a 0) K := by
  refine ⟨h.pos _,h.pos _,h.pos _,?_⟩
  have hx := (abs_le.mp (h.estimate 1)).1
  have hy := (abs_le.mp (h.estimate 2)).1
  norm_num [TiltGains.rate] at hx hy
  have px : (0:ℝ) < final K a 1 := by exact_mod_cast h.pos 1
  have py : (0:ℝ) < final K a 2 := by exact_mod_cast h.pos 2
  have b : logb 2 2 = 1 := by rw [logb,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have e : (2:ℝ)^(n*d+n*d) ≤ (final K a 1*2^(2*K*d))*(final K a 2*2^(2*K*d)) := by
    apply (logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity)).mp
    rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_pow,logb_pow,b]
    push_cast
    linarith only [hx,hy]
  exact_mod_cast e

theorem finance [Fact (M^2 ≤ n)] (a : Three n d M) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (h : ∀ i, Good (plans a i) 29 820 n d (TiltGains.rate ρ n M i))
    (tiny : (4*(D*loan 29 n))^3 ≤ n^2) (hk : 184921 ≤ K)
    (rates : ∀ j, 1 ≤ D * TiltGains.rate ρ n M j) :
    CoreResult K a ∧ DimensionsAt ρ K a ∧ ∀ i, (plans a i).financed 29 K n d := by
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have k : 3*margin 820+1 ≤ K := by unfold margin; omega
  have each := fun i => tilted_runs (h i) (by omega) hd nd tiny k (rates i)
  have fs := fun i => (each i).1
  have dst : DimensionsAt ρ K a := by
    refine ⟨fun i => (each i).2.1,fun i => (each i).2.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show K+3*margin 820 ≤ 2*K by omega)
  exact ⟨⟨dst.area,fun _ _ _ ts => ⟨ts.trace,ts.payments hn nd fs⟩⟩,dst,fs⟩

end
end ThinMatmul.RunLoans
