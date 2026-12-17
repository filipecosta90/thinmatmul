import SectionThreeExchange
import SectionThreeBlock

/-! Sort the three groups of gaps, leaving one gap free at the end.
Every color then undershoots its target by at most four units and the
free gap restores the prescribed total time. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ThinMatmul.Border.Refresh.Poisson
open Finset
noncomputable section
variable {T : ℝ} {Z : Fin 3 → ℝ} {f : (Fin 3 → ℝ) → ℝ}

private theorem leftover (o : Fin 3) (a b c : ℝ)
    (sum : T*Z 0 + T*Z 1 + T*Z 2 = T)
    (u : a ≤ T*Z 0) (u' : T*Z 0-4 ≤ a)
    (v : b ≤ T*Z 1) (v' : T*Z 1-4 ≤ b)
    (w : c ≤ T*Z 2) (w' : T*Z 2-4 ≤ c) :
    (∑ i, |bump o (T-a-b-c) (bump 2 c (bump 1 b (bump 0 a 0))) i - T*Z i|) ≤ 24 := by
  let r := T-a-b-c
  let y := bump 2 c (bump 1 b (bump 0 a 0))
  have rp : 0 ≤ r := by unfold r; linarith
  have small : r ≤ 12 := by unfold r; linarith
  have cost : (∑ i, |bump o r y i - y i|) = r := by
    have term (i : Fin 3) : |bump o r y i - y i| = if i=o then r else 0 := by
      by_cases h : i = o <;> simp [bump,h,abs_of_nonneg rp]
    simp [term]
  have gaps : (∑ i, |y i - T*Z i|) ≤ 12 := by
    rw [Fin.sum_univ_three]
    norm_num [y,bump]
    rw [abs_of_nonpos (sub_nonpos.mpr u),abs_of_nonpos (sub_nonpos.mpr v),
      abs_of_nonpos (sub_nonpos.mpr w)]
    linarith
  have tri := sum_le_sum (s:=univ) fun i _ => abs_sub_le (bump o r y i) (y i) (T*Z i)
  rw [sum_add_distrib,cost] at tri
  exact tri.trans (by linarith only [small,gaps])

theorem ordered_lower (hz : Valid Z) (ht : 0 ≤ T) (hf : Continuous f) (pos : ∀ x, 0 ≤ f x)
    (full : ∀ x, (∑ i, |x i - T*Z i|) ≤ 24 → f x = 1) (o : Fin 3) (s : List (Fin 3)) :
    (∏ i, simplex (counts s i) (T*Z i) * hitRatio (counts s i) (T*Z i)) ≤
      vol f (o::s) 0 T := by
  let w := fun i => simplex (counts s i) (T*Z i) * hitRatio (counts s i) (T*Z i)
  have nonneg (i) := mul_nonneg ht (hz.1 i)
  have wp (i) : 0 ≤ w i := mul_nonneg (simplex_pos _ (nonneg i)) (hit_range ..).1
  have sum : T*Z 0 + T*Z 1 + T*Z 2 = T := by
    rw [← mul_add,← mul_add,← Fin.sum_univ_three,hz.2,mul_one]
  have perm := (List.perm_append_singleton o s).symm.trans ((Refresh.sort s).append_right [o])
  rw [vol_perm hf perm 0 ht,ordered,List.append_assoc,List.append_assoc,Fin.prod_univ_three]
  change w 0 * w 1 * w 2 ≤ _
  rw [mul_assoc]
  refine block hf pos (by simp) (mul_nonneg (wp 1) (wp 2)) (counts s 0)
    (nonneg 0) (by linarith [nonneg 1,nonneg 2]) ?_
  intro a _ ha ha'
  refine block hf pos (by simp) (wp 2) (counts s 1)
    (nonneg 1) (by linarith [nonneg 2]) ?_
  intro b _ hb hb'
  rw [← mul_one (w 2)]
  refine block hf pos (by simp) zero_le_one (counts s 2)
    (nonneg 2) (by linarith) ?_
  intro c _ hc hc'
  rw [vol]
  exact (full _ (leftover o a b c sum ha ha' hb hb' hc hc')).ge

end
end ThinMatmul.Border.Refresh.Poisson
