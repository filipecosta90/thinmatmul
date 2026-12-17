import ClockRoot
import IntegralSpare
import ClearRank

/-! One integral formula with an unconditional bound on rank.
The three-run construction and its copy and dot sizes are selected
before choosing any smooth orders. Only then are denominators
cleared and the projected identities combined over the integers. -/
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralList SmoothOrders GroupedCopies ShortListScale
open RunLoans (final CoreResult)
open SingleRun (Three)
open ClockPlan (Realization)
noncomputable section
variable {μ : ℕ}
variable {n d C I x y k : ℕ} {a : Three n d μ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

private theorem bound_rank (hn : 513 ≤ n) (hd : Φ n ≤ d)
    (m : choices n → ℕ) (D : ∀ p, Cleared.{0} (Target I x y k) (m p))
    (h : ∀ p, m p ≤ 2^commonBits n)
    (cost : ∀ p, ((D p).products:ℝ) ≤ area I x y * factor (7*C+10267) d) :
    ((∑ p, (D p).products*((D p).dim*(D p).dim) : ℕ):ℝ) ≤
      area I x y * factor (7*C+15208) d := by
  classical
  let W := area I x y * factor (7*C+10267) d
  have size : ∀ p, ((D p).dim:ℝ) ≤ factor 2456 d :=
    fun p => (dimensions hn ((D p).fits.trans (h p))).trans (grow (by norm_num) hd)
  push_cast
  calc
    _ ≤ ∑ _p : choices n, W * (factor 2456 d * factor 2456 d) := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul (cost p) (mul_self_le_mul_self (by positivity) (size p))
        (by positivity) (mul_nonneg area_pos nonneg)
    _ = ((choices n).card:ℝ) * (W * (factor 2456 d * factor 2456 d)) := by simp
    _ ≤ factor 29 d * (W * (factor 2456 d * factor 2456 d)) := by
      exact mul_le_mul_of_nonneg_right ((choice_count hn).trans (grow (by norm_num) hd))
        (mul_nonneg (mul_nonneg area_pos nonneg) (mul_nonneg nonneg nonneg))
    _ = _ := by
      unfold W
      rw [show 7*(C:ℝ)+15208 = 29+((7*C+10267)+(2456+2456)) by ring,
        add 29,add (7*(C:ℝ)+10267),add 2456]
      ring

/-- The rank calculation for F.2. Sparse evaluation costs are separate. -/
theorem three_run_rank (hk : 10504 ≤ C) (b : Realization a) (result : CoreResult C a) :
    ∃ r e, ∃ F : ListForm ℤ (Target (actualCopies C a)
      (final C a 1) (final C a 2) (final C a 0)) r e,
      F.multiple id 1 ∧ (r:ℝ) ≤
        area (actualCopies C a) (final C a 1) (final C a 2) * factor (7*C+15208) d := by
  classical
  let B := b.built
  obtain ⟨m,w,res,small,_,unite⟩ := three_run_orders a B.hn B.hm B.hd B.hu
  let R := fun p => B.spare_rank (res p) result b.matchJobs hk
  choose D count _ using fun p => clear_rank (res p).1 (R p)
  let f := fun p => (D p).exponent
  obtain ⟨c,one,_⟩ := unite f (Finset.univ.sup f) fun j => Finset.le_sup (Finset.mem_univ j)
  obtain ⟨F,ok⟩ := project_and_merge m D c one
  refine ⟨_,_,F,ok,bound_rank B.hn ?_ m D small ?_⟩
  · simpa [Φ,BlockVariance.sigma,Nat.mul_assoc] using B.hd
  · intro p
    rw [count]
    exact B.spare_size (res p) result b.matchJobs hk

end
end ThinMatmul.BudgetTransfer
