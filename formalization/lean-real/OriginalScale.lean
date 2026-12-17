import OriginalInputs
import ThinMatmul.WideList
import ThinMatmul.BlockVariance

/-! The growth conditions in Appendix H for the short list.
No upper bound on the tensor exponent is used. -/
namespace ThinMatmul.WindowPower.Unpadded
open WeightedScan RealScores Layer GradedMoments BlockVariance
universe u
variable {J S : Type} [DecidableEq J] [DecidableEq S]
  {K : Type u} [Lean.Grind.CommRing K] {P D n q t d C : ℕ} {γ R : ℝ}

theorem absorbs_padding (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
    (p : WideList.Parameters n (n*sigma n) q t d)
    (growth : (D:ℝ) ≤ Real.exp ((C:ℝ)*(n*sigma n)))
    (rate : (d:ℝ)/(n:ℝ)^2 ≤ γ) (more : 1 < t) :
    2*(D:ℝ) ≤ Real.exp γ := by
  have one : 0 < n := by omega
  have scale : (C*(n*sigma n) + 1)*n^2 ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    calc
      _ ≤ 2*((C+1)*n^2*n^2) := by
        have sq : n*sigma n ≤ n^2 := by
          rw [sq]
          exact Nat.mul_le_mul_left _ (parameters hn).2.2
        have unit : 1 ≤ n^2 := Nat.pow_pos one
        rw [Nat.add_mul C,one_mul]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add
          (Nat.mul_le_mul_left C sq) unit))
      _ = (2*(C+1))*n^4 := by ring
      _ ≤ n*n^4 := Nat.mul_le_mul_right _ hc
      _ = n^5 := by ring
      _ ≤ _ := p.shapes.2.2.2.2.2 more
  have bound : 1 + (C:ℝ)*(n*sigma n) ≤ γ := by
    apply le_trans _ rate
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^2),add_comm]
    exact_mod_cast scale
  calc
    _ ≤ Real.exp 1 * Real.exp ((C:ℝ)*(n*sigma n)) :=
      mul_le_mul (by linarith [Real.add_one_le_exp (1:ℝ)]) growth (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr bound

theorem decay (p : WideList.Parameters n (n*sigma n) q t d)
    (growth : (D:ℝ) ≤ Real.exp ((C:ℝ)*(n*sigma n)))
    (rate : (d:ℝ)/(n:ℝ)^2 ≤ γ) :
    (D:ℝ) * Real.exp (-(t*γ)) ≤ Real.exp ((C:ℝ)*(n*sigma n) - q/(n:ℝ)^2) := by
  have h : (q:ℝ) ≤ (d:ℝ)*t := by exact_mod_cast p.shapes.2.2.1
  have bound : (q:ℝ)/(n:ℝ)^2 ≤ t*γ := by
    refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
    rw [mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left rate (by positivity)
  rw [sub_eq_add_neg,Real.exp_add]
  exact mul_le_mul growth (Real.exp_le_exp.mpr (neg_le_neg bound)) (by positivity) (by positivity)

theorem scaled_inputs (a : Layout J S) (fs : List (Step K S P)) (bs : List (Band S ℝ))
    (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n) (p : WideList.Parameters n (n*sigma n) q t d)
    (pos : 0 < γ) (upper : γ ≤ R) (rate : (d:ℝ)/(n:ℝ)^2 ≤ γ)
    (hD : 1 ≤ D) (pad : a.slots.size ≤ a.orig.size * D)
    (growth : (D:ℝ) ≤ Real.exp ((C:ℝ)*(n*sigma n)))
    (cap : Bounded bs n γ R) (moment : Moments bs a.slots γ n exponential) :
    ∀ c : Code K γ R t, ∀ B ≥ q,
      (cost a fs bs n c B:ℝ)*γ ≤
        ((visits bs * (2*100*16*2305*B*a.orig.size^t*overhead P fs.length D):ℕ):ℝ)*R ∧
      ∀ X : Fin B → List J → K,
        let data := fill a fs bs n c X
        (data.length:ℝ) ≤ (visits bs:ℝ)*2*(a.orig.size:ℝ)^t*
          Real.exp ((C:ℝ)*(n*sigma n) - q/(n:ℝ)^2) ∧
        data = Table.fill fs bs a.slots a.distinct n c (fun i => padded a t (X i)) := by
  intro c
  have ok := original_inputs a fs bs n pos upper p.positive.2.1 hD pad
    (absorbs_padding hn hc p growth rate) cap moment c
  intro B hB
  have small := p.shapes.2.2.2.2.1
  have ht : t*2 ≤ t*n := Nat.mul_le_mul_left _ p.pos
  obtain ⟨bound,eq⟩ := ok B (by omega)
  refine ⟨bound,fun X => ⟨(eq X).1.trans ?_, (eq X).2⟩⟩
  rw [mul_assoc _ (D:ℝ)]
  exact mul_le_mul_of_nonneg_left (decay p growth rate) (by positivity)

end ThinMatmul.WindowPower.Unpadded
