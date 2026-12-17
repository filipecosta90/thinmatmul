import SectionThreePoissonMatch
import SectionThreeOrdered
import SectionThreeCoupling
import SectionThreeTypical
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5500
namespace ThinMatmul.Border.Refresh.Poisson
noncomputable section
open Real Finset MeasureTheory
open scoped Classical
variable {m n k : ℕ} {Z x y : Fin 3 → ℝ} {s t : List (Fin 3)} {i j o : Fin 3}
  {T d h u : ℝ} {ts : List ℝ} {f : (Fin 3 → ℝ) → ℝ}
/-! Condition on the number of arrivals, then sum over the whole
interval [T/2,2T]. This retains a probability of order T⁻². -/

theorem clock_identity (hz : Valid Z) (T : ℝ) (hs : s ∈ words m) :
    pmf T m * (mass Z m (counts s) * goodPart Z T s) =
    exp (-T) * ∏ i, simplex (counts s i) (T*Z i) * hitRatio (counts s i) (T*Z i) := by
  rw [←mul_assoc,split_clock hz _ _ ((counts_total s).trans (word_length hs))]
  simp only [pmf,goodPart,simplex,prod_mul_distrib,← Real.exp_sum,sum_neg_distrib,
    ←mul_sum,hz.2,mul_one,mul_assoc]

theorem conditional (hz : Valid Z) (ht : 0 < T) (hm : T ≤ 2*(m:ℝ)) (o : Fin 3) :
    pmf T m ≤ (2*((m:ℝ)+1))^2 *
      (exp (-T)*layer Z (test (fun i => T*Z i)) o 0 T m) := by
  have a := le_mul_of_one_le_right (positive ht.le m) (match_mass hz ht hm)
  refine a.trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [layer,mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mul_left_comm,clock_identity hz T hs,mul_left_comm (exp (-T)) (wordProb Z s)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    (positive_word hz s)
  exact ordered_lower hz ht.le (test_cont _) (test_pos _) (fun _ h => test_full h) o s

theorem typical (hz : Valid Z) (ht : 100 ≤ T) (o : Fin 3) :
    1/2 ≤ (2*(2*T+1))^2 *
      (exp (-T)*upto Z (test (fun i => T*Z i)) o 0 T ⌊2*T⌋₊) := by
  let c := fun i => T*Z i
  let term := fun m => (2*(2*T+1))^2 * (exp (-T)*layer Z (test c) o 0 T m)
  have tp : 0 < T := by linarith
  have pp (m) := layer_pos hz (test_cont c) (test_pos c) o 0 tp.le m
  rw [upto,mul_sum,mul_sum]
  refine (typical_mass ht).trans ?_
  refine (sum_le_sum (g:=term) (fun m h => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => by
      unfold term;have := pp m;positivity))
  obtain ⟨a,b⟩ := mem_filter.mp h
  have le : (m:ℝ) ≤ 2*T := (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp a))).trans
    (Nat.floor_le (by positivity))
  refine (conditional hz tp b o).trans
    (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (exp_pos _).le (pp m)))
  gcongr

theorem occupation_probability (hz : Valid Z) (ht : Ready ts) (hp : 0 ≤ h)
    (hs : ∀ u ∈ ts, -log (1-u) ≤ h) (small : (2*spanTime ts)*h ≤ 5)
    (time : spanTime ts=n*log 2) (large : 100 ≤ spanTime ts) :
    1/2 ≤ (2*(2*spanTime ts+1))^2 *
      (∑ o, Z o * expect Z ts (onTime Z n ts o)) := by
  have cost := (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0 ≤ 2*spanTime ts)) hp).trans small
  have le (o : Fin 3) := (typical hz large o).trans (mul_le_mul_of_nonneg_left
    (observed hz ht hp hs cost time o) (sq_nonneg _))
  have a := sum_le_sum (s:=univ) (fun o _ => mul_le_mul_of_nonneg_left (le o) (hz.1 o))
  rw [←sum_mul,hz.2,one_mul] at a
  simpa only [mul_left_comm (Z _) ((2*(2*spanTime ts+1))^2),←mul_sum] using a

end
end ThinMatmul.Border.Refresh.Poisson
