import ListGeometry

/-! The copy count after all three runs, including the integer loss
from forming complete groups. Raising this count to the tensor power
incurs at most t−1 additional units of depth. -/
namespace ThinMatmul.BudgetTransfer
open ShortListScale SingleRun
open Population (ell r)
open BlockVariance (sigma)
noncomputable section
variable {μ : ℕ}

def actualCopies {n d : ℕ} (K : ℕ) (a : Three n d μ) :=
  SingleRun.run n (2^(2*K*d*(r n*ell n)*ell n)) a.lists

variable {K n q t d : ℕ}

private theorem round_depth (hn : 513 ≤ n) (p : WideList.Parameters n (Φ n) q t d) :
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

theorem run_bounds_general (hm : μ^2 ≤ n) (hn : 513 ≤ n) (hk : 10504 ≤ K)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (a : Three n d μ) :
    0 < actualCopies K a ∧
    Real.logb 2 (actualCopies K a:ℝ) ≤ (2:ℝ)*K*d*scale n ∧
    (2:ℝ)*K*d*scale n ≤ 10264*d+Real.logb 2 (actualCopies K a:ℝ) := by
  let e := 2*K*d*(r n*ell n)*ell n
  have initial : 2^(21008*d*(r n*ell n)*ell n) ≤ 2^e := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega : 21008 ≤ 2*K)))
  have le : 2^e ≤ 2^(10264*d)*actualCopies K a :=
    (initial_copies a (by omega) hm hd hu initial).2
  have pos : 0 < actualCopies K a := by
    have h := lt_of_lt_of_le (Nat.two_pow_pos e) le
    exact Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at h; omega
  have top : (actualCopies K a:ℝ) ≤ (2:ℝ)^e := by
    exact_mod_cast (show actualCopies K a ≤ 2^e from nonincrease ..)
  have bottom : (2:ℝ)^e ≤ (2:ℝ)^(10264*d)*actualCopies K a := by exact_mod_cast le
  have hi := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) top
  have lo := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) bottom
  have two : Real.logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have eq : (e:ℝ) = 2*K*d*scale n := by
    unfold e scale sigma
    push_cast
    ring
  rw [Real.logb_pow,two,mul_one,eq] at hi
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    two,mul_one,mul_one,eq] at lo
  exact ⟨pos,hi,by simpa using lo⟩


theorem run_bounds (hn : 513 ≤ n) (hk : 10504 ≤ K)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (a : Three n d 0) :
    0 < actualCopies K a ∧
    Real.logb 2 (actualCopies K a:ℝ) ≤ (2:ℝ)*K*d*scale n ∧
    (2:ℝ)*K*d*scale n ≤ 10264*d+Real.logb 2 (actualCopies K a:ℝ) :=
  run_bounds_general (by simp) hn hk hd hu a

theorem exact_copies_sharp (hn : 513 ≤ n) (hk : 10504 ≤ K)
    (p : WideList.Parameters n (Φ n) q t d) (a : Three n d 0) :
    0 < actualCopies K a ∧
    Real.logb 2 (actualCopies K a:ℝ) ≤ (2:ℝ)*K*d*scale n ∧
    |Real.logb 2 ((actualCopies K a:ℝ)^t) - 2*K*q*scale n| ≤ 2*(K:ℝ)*q := by
  obtain ⟨pos,hi,lo⟩ := run_bounds hn hk (roots p).1 (roots p).2 a
  obtain ⟨dt,cap,err⟩ := round_depth hn p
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

theorem exact_copies (hn : 513 ≤ n) (hk : 10504 ≤ K)
    (p : WideList.Parameters n (Φ n) q t d) (a : Three n d 0) :
    0 < actualCopies K a ∧
    Real.logb 2 (actualCopies K a:ℝ) ≤ (2:ℝ)*K*d*scale n ∧
    |Real.logb 2 ((actualCopies K a:ℝ)^t) - 2*K*q*scale n| ≤ (30792+4*(K:ℝ))*q := by
  obtain ⟨pos,hi,err⟩ := exact_copies_sharp hn hk p a
  exact ⟨pos,hi,err.trans (mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) K]) (Nat.cast_nonneg q))⟩

end
end ThinMatmul.BudgetTransfer
