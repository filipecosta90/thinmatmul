import TossMoment
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail.Toss
open Real
noncomputable section
open Occupancy (duration occupy)
open Gains (A B)
variable {ρ t a x y : ℝ} {ts : List ℝ}


def length (ts : List ℝ) := (ts.map duration).sum
def squares (ts : List ℝ) := (ts.map fun t => t^2).sum

theorem small_initial (lo : 0≤ρ) (hi : ρ≤1) (ha : |a| ≤ 1/16) (m : Axis) (b : Mark) :
    |a*potential ρ m b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha (potential_bound lo hi m b) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem moments (lo : 0≤ρ) (hi : ρ≤1) (h : ∀ t∈ts, Legal ρ t) (ha : |a| ≤ 1/16)
    (b : Mark) (m : Axis) :
    play ρ ts b (fun p => Real.exp (a * value ρ m (length ts) p)) ≤
      Real.exp (a*potential ρ m b + 1 + 3*squares ts + 32*a^2*weight m*length ts) := by
  induction ts generalizing b with
  | nil =>
    have small := (abs_le.mp (small_initial lo hi ha m b)).1
    simp only [play,length,squares,List.map_nil,List.sum_nil,Real.exp_le_exp]
    cases m <;> simp only [value] <;> linarith
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    let rest := 1 + 3*squares ts + 32*a^2*weight m*length ts
    let c := Real.exp (a * potential ρ m b + rest)
    have loc (d : Draw) :
        play ρ ts (after b d) (fun p => Real.exp
          (a*value ρ m (length (t::ts)) ((gain t b d).plus p))) ≤
        c * Real.exp (a*step ρ m t b d) := by
      rw [show length (t::ts) = duration t + length ts by simp [length]]
      simp only [value_add,mul_add,Real.exp_add]
      rw [play_scale]
      apply (mul_le_mul_of_nonneg_left (ih h.2 (after b d)) (exp_pos _).le).trans_eq
      unfold c rest step
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    rw [play]
    apply (h.1.mono loc).trans
    rw [toss_scale]
    refine (mul_le_mul_of_nonneg_left (h.1.exponential ha m b) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    simp only [rest,squares,length,List.map_cons,List.sum_cons]
    ring

structure Fine (ρ : ℝ) (n : ℕ) (ts : List ℝ) : Prop where
  lo : 0 ≤ ρ
  hi : ρ ≤ 1
  legal : ∀ t∈ts, Legal ρ t
  len : length ts = n
  small : squares ts ≤ 10

end
end ThinMatmul.Border.Tail.Toss
