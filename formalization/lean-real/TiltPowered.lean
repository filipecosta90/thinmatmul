import TiltFunding

/-! All four integer dimensions survive passage to tensor powers with
linear-in-q logarithmic errors. The estimate for the width retains the
dependence on the tilt, even when the number of factors is unbounded. -/

set_option autoImplicit false

namespace ThinMatmul.BudgetTransfer
open ShortListScale SingleRun
open Population (ell r)
open BlockVariance (sigma)
noncomputable section

variable {M K n q t d : ℕ}

theorem tilt_depth (hn : 513 ≤ n) (p : WideList.Parameters n (Φ n) q t d) :
    q ≤ d*t ∧ d*t ≤ 2*q ∧ ((d:ℝ)*t-q)*scale n ≤ q := by
  have step : (t-1)*n^5 ≤ q := by
    rw [p.power]
    exact Scaling.loss (Nat.pow_pos p.positive.1) q
  have bound : sigma n*ell n ≤ n^5 := by
    have le := Population.ell_small (show 257 ≤ n by omega)
    rw [show n^5 = n*n^4 from pow_succ' n 4]
    exact Nat.mul_le_mul (BlockVariance.parameters hn).2.2
      ((show ell n ≤ n by omega).trans (Nat.le_self_pow (by decide) n))
  have gap := p.shapes.2.2.2.1
  have small : d*t-q ≤ t-1 := by omega
  have cost := (Nat.mul_le_mul small bound).trans step
  have t1 : t-1 ≤ q := (Nat.le_mul_of_pos_right _ (Nat.pow_pos p.positive.1)).trans step
  have dt := p.shapes.2.2.1
  refine ⟨dt,by omega,?_⟩
  unfold scale
  rw [← Nat.cast_mul,← Nat.cast_sub dt,← Nat.cast_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr cost

theorem tilt_copies (hm : M^2 ≤ n) (hn : 513 ≤ n) (hk : 10504 ≤ K)
    (p : WideList.Parameters n (Φ n) q t d) (a : Three n d M) :
    0 < actualCopies K a ∧
    Real.logb 2 (actualCopies K a:ℝ) ≤ (2:ℝ)*K*d*scale n ∧
    |Real.logb 2 ((actualCopies K a:ℝ)^t) - 2*K*q*scale n| ≤ 2*(K:ℝ)*q := by
  obtain ⟨pos,hi,lo⟩ := run_bounds_general hm hn hk (roots p).1 (roots p).2 a
  obtain ⟨dt,cap,err⟩ := tilt_depth hn p
  have dt' : (q:ℝ) ≤ (d:ℝ)*t := by exact_mod_cast dt
  have cap' : (d:ℝ)*t ≤ 2*(q:ℝ) := by exact_mod_cast cap
  have large : (10504:ℝ) ≤ K := by exact_mod_cast hk
  have sc : 0 ≤ scale n := zero_le_one.trans (scale_one hn)
  refine ⟨pos,hi,?_⟩
  rw [Real.logb_pow,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg t),cap',
      mul_le_mul_of_nonneg_left dt' (show 0 ≤ (K:ℝ)*scale n by positivity),
      mul_le_mul_of_nonneg_right large (Nat.cast_nonneg q),Nat.cast_nonneg (α := ℝ) q]
  · linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left err (Nat.cast_nonneg K)]


end
end ThinMatmul.BudgetTransfer

namespace ThinMatmul.RunLoans
open ShortListScale SingleRun Real
open BudgetTransfer (tilt_depth)
noncomputable section
variable {M K n q t d : ℕ} {ρ : ℝ} {a : Three n d M}

theorem tilt_unit (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hm : M^2 ≤ n) (hn : 513 ≤ n) (i : Fin 3) :
    0 ≤ TiltGains.rate ρ n M i ∧ TiltGains.rate ρ n M i ≤ 1 := by
  unfold TiltGains.rate
  split
  · have small : (M:ℝ)/n ≤ 1/16 := (TiltGains.narrow (by omega : 257 ≤ n) hm).2
    have a : 0 ≤ 1-ρ := by linarith
    have b : ρ*(1-ρ) ≤ 1/4 := by nlinarith [sq_nonneg (ρ-1/2)]
    refine ⟨by positivity,?_⟩
    rw [mul_assoc,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (by linarith)
  · split <;> constructor <;> linarith

theorem DimensionsAt.power (h : DimensionsAt ρ K a) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (hm : M^2 ≤ n) (hn : 513 ≤ n) (p : WideList.Parameters n (Φ n) q t d) (i : Fin 3) :
    |logb 2 ((final K a i ^ t:ℕ):ℝ) - 2*TiltGains.rate ρ n M i*n*q| ≤ (6*K+4:ℝ)*q := by
  obtain ⟨_,_,lower,upper,many,_⟩ := p.shapes
  have l : (q:ℝ) ≤ (d:ℝ)*t := by exact_mod_cast lower
  have u : (d:ℝ)*t ≤ q+(t:ℝ) := by exact_mod_cast upper.le
  have tn : (t:ℝ)*n ≤ 2*q := by exact_mod_cast many
  have dt : (d:ℝ)*t ≤ 2*q := by exact_mod_cast (tilt_depth hn p).2.1
  obtain ⟨lo,hi⟩ := tilt_unit h₀ h₁ hm hn i
  have bottom := mul_le_mul_of_nonneg_left l
    (show 0 ≤ 2*TiltGains.rate ρ n M i*n by positivity)
  have top := mul_le_mul_of_nonneg_left u
    (show 0 ≤ 2*TiltGains.rate ρ n M i*n by positivity)
  have cap := mul_le_mul_of_nonneg_right hi (show 0 ≤ (t:ℝ)*n by positivity)
  have b := h.estimate i
  have cost := mul_le_mul_of_nonneg_left dt (Nat.cast_nonneg (α:=ℝ) K)
  rw [Nat.cast_pow,logb_pow,abs_le]
  have g := mul_le_mul_of_nonneg_left (abs_le.mp b).1 (Nat.cast_nonneg t)
  have e := mul_le_mul_of_nonneg_left (abs_le.mp b).2 (Nat.cast_nonneg t)
  constructor <;> linarith only [cost,bottom,top,cap,tn,g,e,
    Nat.cast_nonneg (α:=ℝ) q,show 0 ≤ (K:ℝ)*q by positivity]

theorem DimensionsAt.asymmetric (h : DimensionsAt ρ K a) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (hm : M^2 ≤ n) (hn : 513 ≤ n) (p : WideList.Parameters n (Φ n) q t d) :
    |logb 2 ((final K a 1 ^ t:ℕ):ℝ) - 2*(1-ρ)*n*q| ≤ (6*K+4:ℝ)*q ∧
    |logb 2 ((final K a 2 ^ t:ℕ):ℝ) - 2*ρ*n*q| ≤ (6*K+4:ℝ)*q ∧
    |logb 2 ((final K a 0 ^ t:ℕ):ℝ) - 2*ρ*(1-ρ)*(n+2*(M:ℝ))*q| ≤ (6*K+4:ℝ)*q := by
  have h' := h.power h₀ h₁ hm hn p
  refine ⟨h' 1,h' 2,?_⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast p.positive.1
  have e : 2*TiltGains.rate ρ n M 0*n*q = 2*ρ*(1-ρ)*(n+2*(M:ℝ))*q := by
    norm_num [TiltGains.rate]
    field_simp; simp
  rw [← e]
  exact h' 0

end
end ThinMatmul.RunLoans
