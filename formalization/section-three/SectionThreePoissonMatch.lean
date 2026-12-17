import SectionThreeHit
import SectionThreePoissonCounts

/-! Each long interval loses at most a sixth of the mass. Grouping the
remaining mass by two counts gives the matching bound by Cauchy–Schwarz. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
namespace ThinMatmul.Border.Refresh.Poisson
open Real Finset
noncomputable section
open scoped Classical
variable {Z : Fin 3 → ℝ} {m n : ℕ} {T : ℝ} {s t : List (Fin 3)}

def goodPart (Z : Fin 3 → ℝ) (T : ℝ) (s : List (Fin 3)) :=
  ∏ i, hitRatio (counts s i) (T*Z i)

private theorem generating (hz : Valid Z) (i : Fin 3) (r : ℝ) (m : ℕ) :
    (∑ s ∈ words m, wordProb Z s * r^(counts s i)) = (1-Z i*(1-r))^m := by
  induction m with
  | zero => simp [words,wordProb,counts]
  | succ m ih =>
    have step : 1-Z i*(1-r) = ∑ j, (Z j - if j=i then Z j*(1-r) else 0) := by
      rw [sum_sub_distrib,hz.2,sum_ite_eq',ite_eq_left (mem_univ i)]
    rw [words,sum_image (by
      rintro ⟨a,x⟩ _ ⟨b,y⟩ _ h
      simp at h
      exact Prod.ext h.1 h.2),sum_product,pow_succ',← ih,step,Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : j=i
    · subst j
      simp only [wordProb,List.map_cons,List.prod_cons,counts,List.count_cons,
        beq_self_eq_true,ite_true,pow_succ]
      ring
    · simp only [wordProb,List.map_cons,List.prod_cons,counts,List.count_cons_of_ne h,
        ite_eq_right h,sub_zero,mul_assoc]

private theorem decay (lt : 4 < T) (hm : T ≤ 2*(m:ℝ)) :
    (1-4/T)^m ≤ 1/6 := by
  have ht : 0 < T := by linarith
  have r : 0 ≤ 1-4/T := sub_nonneg.mpr ((div_le_one ht).mpr lt.le)
  have e : 1-4/T ≤ exp (-(4/T)) := by linarith only [add_one_le_exp (-(4/T))]
  have e2 : (6:ℝ) ≤ exp 2 := by
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/5+1) (add_one_le_exp (1/5)) 10
    rw [← exp_nat_mul] at p
    norm_num at p
    exact le_trans (by norm_num) p
  refine (pow_le_pow_left₀ r e m).trans ?_
  rw [← exp_nat_mul,mul_neg,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  refine e2.trans (exp_le_exp.mpr ?_)
  rw [← mul_div_assoc,le_div_iff₀ ht]
  linarith only [hm]

private theorem miss (hz : Valid Z) (ht : 0 < T) (hm : T ≤ 2*(m:ℝ)) (i : Fin 3) :
    (∑ s ∈ words m, wordProb Z s * (1-hitRatio (counts s i) (T*Z i))) ≤ 1/6 := by
  by_cases h : T*Z i ≤ 4
  · simp [hitRatio,h]
  have zp : 0 < Z i := by
    apply lt_of_mul_lt_mul_left _ ht.le
    rw [mul_zero]
    linarith
  have big : 4 < T := (lt_of_not_ge h).trans_le
    (mul_le_of_le_one_right ht.le (mark_le hz i))
  simp only [hitRatio,ite_eq_right h,sub_sub_cancel,generating hz]
  rw [show Z i * (4 / (T*Z i)) = 4/T by field_simp]
  exact decay big hm

private theorem product_bound (v : Fin 3 → ℝ) (h : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    0 ≤ ∏ i, v i ∧ (∏ i, v i) ≤ 1 ∧ 1 - (∏ i, v i) ≤ ∑ i, (1-v i) := by
  rw [Fin.prod_univ_three,Fin.sum_univ_three]
  have q := mul_nonneg (h 0).1 (h 1).1
  have u := (mul_le_of_le_one_right (h 0).1 (h 1).2).trans (h 0).2
  refine ⟨mul_nonneg q (h 2).1,(mul_le_of_le_one_right q (h 2).2).trans u,?_⟩
  linarith only [mul_nonneg (sub_nonneg.mpr (h 0).2) (sub_nonneg.mpr (h 1).2),
    mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (h 2).2)]

theorem goodPart_range (Z : Fin 3 → ℝ) (T : ℝ) (s : List (Fin 3)) :
    0 ≤ goodPart Z T s ∧ goodPart Z T s ≤ 1 := by
  have h := product_bound (fun i => hitRatio (counts s i) (T*Z i)) (fun i => hit_range _ _)
  exact ⟨h.1,h.2.1⟩

theorem goodPart_half (hz : Valid Z) (ht : 0 < T) (hm : T ≤ 2*(m:ℝ)) :
    1/2 ≤ ∑ s ∈ words m, wordProb Z s * goodPart Z T s := by
  have total : ∑ s ∈ words m, wordProb Z s = 1 := by
    simpa using generating hz 0 1 m
  have lost : (∑ s ∈ words m, wordProb Z s * (1 - goodPart Z T s)) ≤
      ∑ _i : Fin 3, (1:ℝ)/6 := by
    refine le_trans (b := ∑ s ∈ words m, wordProb Z s *
        ∑ i, (1-hitRatio (counts s i) (T*Z i))) ?_ ?_
    · exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (product_bound (fun i => hitRatio (counts s i) (T*Z i))
          (fun i => hit_range _ _)).2.2 (positive_word hz s)
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun i _ => miss hz ht hm i
  simp only [mul_sub,mul_one,sum_sub_distrib,total,Fin.sum_univ_three] at lost
  linarith only [lost]

private def key (s : List (Fin 3)) := (counts s 0, counts s 1)

private theorem counts_eq (hs : s ∈ words m) (ht : t ∈ words m)
    (h : key s = key t) : counts s = counts t := by
  have u := (counts_total s).trans (word_length hs)
  have v := (counts_total t).trans (word_length ht)
  rw [Fin.sum_univ_three] at u v
  have a : counts s 0 = counts t 0 := congrArg Prod.fst h
  have b : counts s 1 = counts t 1 := congrArg Prod.snd h
  have c : counts s 2 = counts t 2 := by omega
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem match_mass (hz : Valid Z) (ht : 0 < T) (hm : T ≤ 2*(m:ℝ)) :
    1 ≤ (2*((m:ℝ)+1))^2 * ∑ s ∈ words m,
      wordProb Z s * (mass Z m (counts s) * goodPart Z T s) := by
  let D := range (m+1) ×ˢ range (m+1)
  let wt (s : List (Fin 3)) := wordProb Z s * goodPart Z T s
  let Q (j : ℕ × ℕ) := ∑ s ∈ words m with key s = j, wt s
  have into (s) (hs : s ∈ words m) : key s ∈ D := by
    have le (i : Fin 3) : counts s i ≤ m :=
      List.count_le_length.trans_eq (word_length hs)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le 0)),
      mem_range.mpr (Nat.lt_succ_of_le (le 1))⟩
  have total : 1/2 ≤ ∑ j ∈ D, Q j := by
    unfold Q
    rw [sum_fiberwise_of_maps_to into]
    exact goodPart_half hz ht hm
  have small (s) (hs : s ∈ words m) : Q (key s) ≤ mass Z m (counts s) := by
    refine le_trans (b := ∑ t ∈ words m with key t = key s, wordProb Z t)
      (sum_le_sum fun t _ => mul_le_of_le_one_right (positive_word hz t)
        (goodPart_range Z T t).2) ?_
    apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => positive_word hz t)
    intro t ht
    obtain ⟨mem,e⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem,counts_eq mem hs e⟩
  have squares : (∑ j ∈ D, Q j^2) ≤ ∑ s ∈ words m,
      wordProb Z s * (mass Z m (counts s) * goodPart Z T s) := by
    refine le_trans (b := ∑ s ∈ words m, wt s * Q (key s)) ?_ ?_
    · rw [← sum_fiberwise_of_maps_to into]
      refine sum_le_sum fun j _ => ?_
      rw [sq,show Q j * Q j =
          (∑ s ∈ words m with key s = j, wt s) * Q j from rfl,Finset.sum_mul]
      refine sum_le_sum fun s hs => ?_
      rw [(mem_filter.mp hs).2]
    refine sum_le_sum fun s hs => ?_
    have p : 0 ≤ wt s := mul_nonneg (positive_word hz s) (goodPart_range Z T s).1
    exact (mul_le_mul_of_nonneg_left (small s hs) p).trans_eq (by unfold wt;ring)
  have cs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) Q
  have card : (D.card:ℝ) = ((m:ℝ)+1)^2 := by simp [D,sq]
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card] at cs
  have h := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) total 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left squares (sq_nonneg _)))
  linarith only [h]

end
end ThinMatmul.Border.Refresh.Poisson
