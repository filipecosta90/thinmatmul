import CurveStock

/-! Prefix estimates for the actual three-way counts. The same scalar
envelope bounds all coordinates, and its payment telescopes the errors. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open RunClock (Counts)
open Shape (rotate)
open ThinMatmul.Dyadic (Pair frac)
open RealScores (logarithm)
noncomputable section

variable {w : Choice} {s : ℕ} {c : Counts} {q : Pair} {ps : List Pair}
  {z : Leg → ℝ}

def counts (w : Choice) (s : ℕ) : List Pair → Counts
  | [] => ⟨s,0,0⟩
  | q::ps => move q (w q) (counts w s ps)

def ideal (z : Leg → ℝ) (w : Choice) (ps : List Pair) :=
  Gains.evaluate logarithm z (ps.map (fun q => (frac ℝ q,w q)))

def score (w : Choice) (s : ℕ) (j : Leg) : List Pair → ℝ
  | [] => 0
  | q::ps => score w s j ps + frac ℝ q * load (w q) (counts w s ps) j

def due (s : ℕ) : List Pair → ℝ
  | [] => s
  | q::ps => (1-frac ℝ q)*due s ps + 2

theorem total (w : Choice) (s : ℕ) (ps : List Pair) : all (counts w s ps) = s := by
  induction ps with
  | nil => rfl
  | cons q ps ih => rw [counts,move_all,ih]

theorem ideal_step (z : Leg → ℝ) (w : Choice) (q : Pair) (ps : List Pair) :
    ideal z w (q::ps) = Gains.next logarithm z (ideal z w ps) (frac ℝ q) (w q) := rfl

theorem estimate (law : Gains.Law [.x,.y,.z] z) (w : Choice) (s : ℕ)
    (good : ∀ q ∈ ps, q.Valid) (i : Leg) :
    |(loc (counts w s ps) i:ℝ)-s*(ideal z w ps).v i| ≤ due s ps := by
  induction ps with
  | nil =>
    have a := mul_le_mul_of_nonneg_left (law.unit i).1 (Nat.cast_nonneg (α:=ℝ) s)
    have b := mul_le_mul_of_nonneg_left (law.unit i).2 (Nat.cast_nonneg (α:=ℝ) s)
    change |(loc ⟨s,0,0⟩ i:ℝ)-s*z i| ≤ (s:ℝ)
    cases i <;> simp only [abs_le,loc,Nat.cast_zero] <;> constructor <;>
      linarith [Nat.cast_nonneg (α:=ℝ) s]
  | cons q ps ih =>
    have hq := good q List.mem_cons_self
    have small := (Dyadic.frac_spec (K:=ℝ) hq).2.1
    have e := move_rate hq (w q) i (counts w s ps)
    rw [total] at e
    have f := mul_le_mul_of_nonneg_left
      (ih (fun _ h => good _ (List.mem_cons_of_mem _ h))) (by linarith : 0 ≤ 1-frac ℝ q)
    rw [counts,due,ideal_step]
    simp only [Gains.next,Gains.update,abs_le]
    have t := abs_le.mp e
    have a := abs_le.mp (show |(1-frac ℝ q) *
      ((loc (counts w s ps) i:ℝ)-s*(ideal z w ps).v i)| ≤ (1-frac ℝ q)*due s ps by
        rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-frac ℝ q)]; exact f)
    constructor <;> linarith only [t.1,t.2,a.1,a.2]

theorem charged (law : Gains.Law [.x,.y,.z] z) (w : Choice) (s : ℕ)
    (good : ∀ q ∈ ps, q.Valid) (i j : Leg) :
    |(load i (counts w s ps) j:ℝ) - s*(Gains.bit ℝ i (rotate j)*(ideal z w ps).v (rotate (rotate j))
        + Gains.bit ℝ i (rotate (rotate j))*(ideal z w ps).v (rotate j))| ≤ due s ps := by
  have a := estimate law w s good (rotate j)
  have b := estimate law w s good (rotate (rotate j))
  have p := (abs_nonneg _).trans a
  cases i <;> cases j <;> simp [load,rotate,Gains.bit] at a b ⊢ <;> assumption

theorem weighted (law : Gains.Law [.x,.y,.z] z) (w : Choice) (s : ℕ)
    (good : ∀ q ∈ ps, q.Valid) (j : Leg) :
    |score w s j ps - s*(ideal z w ps).b (rotate j) (rotate (rotate j))| + due s ps ≤
      s + 2*(ps.length:ℝ) := by
  induction ps with
  | nil => simp [score,due,ideal,Gains.evaluate,Gains.initial]
  | cons q ps ih =>
    have hq := good q List.mem_cons_self
    have valid := fun p h => good p (List.mem_cons_of_mem q h)
    have t := (Dyadic.frac_spec (K:=ℝ) hq).1.le
    have e := mul_le_mul_of_nonneg_left (charged law w s valid (w q) j) t
    rw [← abs_of_nonneg t,← abs_mul,abs_of_nonneg t] at e
    rw [score,due,ideal_step,List.length_cons,Nat.cast_add,Nat.cast_one]
    simp only [Gains.next]
    have a := abs_le.mp e
    have b := abs_le.mp (le_sub_iff_add_le.mpr (ih valid))
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

end
end ThinMatmul.Aspect.Splits
