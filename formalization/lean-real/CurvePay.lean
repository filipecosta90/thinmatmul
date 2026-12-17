import CurveRoom
import CurveAggregate

/-! A group's integral return, after floors, digit reuse and the
convolution. The right-hand side explicitly counts all three losses. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open PackedBranch (Dots Job returned finalDots)
open SingleRun (ranks admissible)
open RunLoans (held)
open Real (log)
open Scale (Loan)
noncomputable section
variable {n s : ℕ} {i : Fin 3} {j : Job} {jobs : List Job} {V : Dots}

theorem row_credit (j : Job) (i : Fin 3) :
    RunLoans.Pool.credit (row j i) +
      log ((if j.batch.held = i then j.batch.M else 1:ℕ):ℝ) = earned i (receipt j) := by
  have p : 0 < j.batch.M := PackedHistory.bin_pos j.batch.fit
  rw [RunLoans.Pool.credit,(row_eq j i).1,(row_eq j i).2,earned,receipt]
  by_cases h : i = j.batch.held
  · subst i
    simp only [PackedBranch.Job.after,PackedBranch.Job.before,PackedBranch.Job.exit,
      PackedBranch.Job.entry,PackedBranch.place,ite_true,Nat.cast_pow,ZeroTilt.factor]
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    ring
  · simp [h,Ne.symm h,PackedBranch.Job.after,PackedBranch.Job.before,
      PackedBranch.place,PackedBranch.units]

theorem held_step (j : Job) (i : Fin 3) (jobs : List Job) :
    ranks (held i ((j::jobs).map Job.batch)) =
      (if j.batch.held = i then j.batch.M else 1)*ranks (held i (jobs.map Job.batch)) := by
  by_cases h : j.batch.held = i <;> simp [h,held,ranks]

theorem final (hn : 257 ≤ n) (fit : Ready n jobs V) (i : Fin 3) (hv : 0 < V i) :
    let m := finalDots (n^50) (singles jobs) V i
    0 < m ∧
    |log (m:ℝ) - log (V i:ℝ) + log (ranks (held i (jobs.map Job.batch)):ℝ) -
      balance i (jobs.map receipt)| ≤ 2*jobs.length := by
  induction jobs generalizing V with
  | nil => simp [singles,finalDots,hv,ranks,held,balance]
  | cons j jobs ih =>
    have big : 3 ≤ n^50 := (show 3 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)
    let W := returned [j] (n^50) V
    have step : 0 < W i ∧ |log (W i:ℝ)-log (V i:ℝ)-RunLoans.Pool.credit (row j i)| ≤ 2 :=
      RunLoans.Pool.crop_log big (PackedBranch.events_spec [j] i).1 (fit.1 i)
    obtain ⟨wp,k⟩ := ih (V:=W) fit.2 step.1
    have p : 0 < (if j.batch.held = i then j.batch.M else 1 : ℕ) := by
      split; exact PackedHistory.bin_pos j.batch.fit; decide
    have r := RunLoans.ranks_pos (held i (jobs.map Job.batch))
    refine ⟨wp,?_⟩
    change |log (finalDots (n^50) (singles jobs) W i:ℝ) - _ + _ -
      (earned i (receipt j) + balance i (jobs.map receipt))| ≤ _
    rw [held_step,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      ← row_credit,List.length_cons,Nat.cast_succ,abs_le]
    constructor <;> linarith only [abs_le.mp step.2,abs_le.mp k]

theorem back (hn : 257 ≤ n) (fit : Ready n jobs V) (i : Fin 3) (hv : 0 < V i)
    (ad : admissible n (jobs.map Job.batch)) (s : ℕ) :
    let m := Loan.back n ⟨s,singles jobs,V⟩ i
    0 < m ∧ |log (m:ℝ)-log (V i:ℝ)- balance i (jobs.map receipt)| ≤
      2*jobs.length + RunLoans.columnBits n (jobs.map Job.batch) := by
  have d := RunLoans.dot_pos n (jobs.map Job.batch) i
  obtain ⟨p,k⟩ := final hn fit i hv
  have h := RunLoans.dot_log ad i
  have eq : Loan.back n ⟨s,singles jobs,V⟩ i =
      finalDots (n^50) (singles jobs) V i * RunLoans.dot n (jobs.map Job.batch) i := by
    simp only [Loan.back,PackedBranch.times,SingleRun.count,single_eq]; rfl
  dsimp only
  rw [eq]
  refine ⟨Nat.mul_pos p d,?_⟩
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),abs_le]
  constructor <;> linarith only [abs_le.mp h,abs_le.mp k]

end
end ThinMatmul.Aspect.Splits
