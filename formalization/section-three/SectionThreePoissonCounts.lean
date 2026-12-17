import GroupRefreshScale
import RefreshDuration
import GlobalBorderCore
import RefreshBound
import RefreshWords

/-! Split a Poisson clock into the three intervals of lengths t*z i.
Conditional on n arrivals, their interval counts have exactly the law
of the counts of n independent output labels. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
namespace ThinMatmul.Border.Refresh.Poisson
open Real Finset
noncomputable section
open scoped Classical
variable {m n k : ℕ} {Z : Fin 3 → ℝ} {s t : List (Fin 3)} {l : List ℕ}
  {B : List (List ℝ)} {L : List ℝ} {o : Fin 3} {w : Path}

def pmf (u : ℝ) (j : ℕ) := exp (-u) * (u^j / j.factorial)

theorem normalized (u : ℝ) : HasSum (pmf u) 1 := by
  have e := (NormedSpace.expSeries_div_hasSum_exp u).mul_left (exp (-u))
  rw [← exp_eq_exp_ℝ,← exp_add,neg_add_cancel,exp_zero] at e
  exact e

theorem positive {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ pmf u j := by
  unfold pmf
  positivity

theorem step (u : ℝ) (j : ℕ) : (↑j+1 : ℝ) * pmf u (j+1) = u * pmf u j := by
  simp only [pmf,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

def counts (s : List (Fin 3)) (i : Fin 3) := s.count i

theorem counts_total (s : List (Fin 3)) : ∑ i, counts s i = s.length := by
  rw [Fin.sum_univ_three]
  simpa [ordered,counts,add_assoc] using (sort s).length_eq.symm

def mass (Z : Fin 3 → ℝ) (n : ℕ) (a : Fin 3 → ℕ) :=
  ∑ s ∈ words n with counts s = a, wordProb Z s

def sub (a : Fin 3 → ℕ) (i j : Fin 3) := a j - (if i=j then 1 else 0)

theorem counts_cons (a : Fin 3 → ℕ) (i : Fin 3) (s : List (Fin 3)) :
    counts (i::s) = a ↔ 0 < a i ∧ counts s = sub a i := by
  constructor
  · rintro rfl
    refine ⟨by simp [counts],?_⟩
    funext j
    by_cases h : i=j <;> simp [counts,sub,h]
  · rintro ⟨p,e⟩
    funext j
    have u := congrFun e j
    by_cases h : i=j
    · subst j
      simp only [counts,sub,List.count_cons,beq_self_eq_true,ite_true] at *
      omega
    · simpa [counts,List.count_cons,h] using (show counts s j = a j by simpa [sub,h] using u)

theorem mass_step (Z : Fin 3 → ℝ) (a : Fin 3 → ℕ) (n : ℕ) :
    mass Z (n+1) a = ∑ i, if 0 < a i then Z i * mass Z n (sub a i) else 0 := by
  rw [mass,sum_filter,words,sum_image (by
      rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h
      simp at h
      exact Prod.ext h.1 h.2),sum_product]
  refine sum_congr rfl fun i _ => ?_
  by_cases p : 0 < a i
  · simp only [counts_cons,p,true_and,ite_true,mass,sum_filter,Finset.mul_sum,mul_ite,
      mul_zero,wordProb,List.map_cons,List.prod_cons]
  · simp [counts_cons,p]

theorem split_clock (hz : Valid Z) (u : ℝ) (a : Fin 3 → ℕ) (h : ∑ i, a i = n) :
    pmf u n * mass Z n a = ∏ i, pmf (u*Z i) (a i) := by
  induction n generalizing a with
  | zero =>
    have f (i : Fin 3) : a i = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.le)
    rw [show a = fun _ => 0 from funext f]
    have m0 : mass Z 0 (fun _ => 0) = 1 := by
      simp [mass,words,sum_filter,wordProb,show counts [] = fun _ => 0 by funext i;simp [counts]]
    simp only [pmf, pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,m0,← Real.exp_sum,
      sum_neg_distrib,← Finset.mul_sum,hz.2]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    rw [mass_step,← mul_assoc,step,Finset.mul_sum]
    have total : (n:ℝ)+1 = ∑ i, (a i:ℝ) := by exact_mod_cast h.symm
    rw [total,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases p : 0 < a i
    · rw [ite_eq_left p]
      have less : ∑ j, sub a i j = n := by
        have add : ∀ j, sub a i j + (if i=j then 1 else 0) = a j := by
          intro j
          by_cases e : i=j
          · subst j;simp [sub,Nat.sub_add_cancel p]
          · simp [sub,e]
        have he := sum_congr (s₂:=univ) rfl (fun j _ => add j)
        rw [sum_add_distrib,h] at he
        simpa using he
      rw [show u * pmf u n * (Z i * mass Z n (sub a i)) =
        (u*Z i)*(pmf u n * mass Z n (sub a i)) by ring,ih _ less]
      rw [← mul_prod_erase _ _ (mem_univ i),← mul_assoc,sub,ite_eq_left (rfl : i=i),← step]
      rw [Nat.sub_add_cancel p,← mul_prod_erase _ (fun j => pmf (u*Z j) (a j)) (mem_univ i),
        ← mul_assoc,Nat.cast_sub p,Nat.cast_one,sub_add_cancel]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [sub,ite_eq_right (mem_erase.mp hj).1.symm,Nat.sub_zero]
    · simp [Nat.eq_zero_of_not_pos p]

end
end ThinMatmul.Border.Refresh.Poisson
