import BorderPairTouch
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ThinMatmul.Border.Paired
open Real Global Tail
variable {r p : ℕ} {P : Policy ℚ} {x : Tail.Mark} {m : Tail.Move}

def toll (r : ℕ) := logb 2 (2*(r:ℝ)+2)
theorem toll_nonneg (r : ℕ) : 0 ≤ toll r :=
  logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) r])

namespace Touch
variable (mch : Touch r p P x m)
include mch

theorem branch (b : Bool) (ok : P.task [] = none → b = false) (i : Fin 3) :
    (P.tree []).chance b i = if Dyad.mark (aim x) (aim m.aim) i then
        (if b then m.chance (1/2) else 1-m.chance (1/2)) else 1 := by
  by_cases e : x=m.aim
  · rw [ok (mch.clear.mpr e)]
    simp [Node.chance,mch.left,e,Dyad.mark]
  simp [Node.chance,mch.left,e,eq_comm (a:=i) (b:=(P.tree []).held),mch.active i e]

theorem paid (b : Bool) (ok : P.task [] = none → b = false) (i : Fin 3) :
    0 < (P.tree []).chance b i ∧
    logb 2 (P.factor i b) - logb 2 ((P.tree []).chance b i) = pay i x m b := by
  have big : (2:ℝ) ≤ p := by exact_mod_cast mch.large
  have hp : (0:ℝ) < p := by linarith
  rw [mch.branch b ok i,mch.factor,pay]
  by_cases e : Dyad.mark (aim x) (aim m.aim) i
  · simp only [ite_eq_left e]
    have a := mch.eq
    by_cases aim : m.aim = none
    · rw [ite_eq_left aim,add_zero] at a
      have q := (eq_div_iff hp.ne').mpr a
      rw [ite_eq_left aim,q]
      have d : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
      cases b
      · simp only [Bool.false_eq_true,ite_false]
        rw [← logb_div (by positivity) d.ne']
        exact ⟨d,congrArg _ (by field_simp)⟩
      simp only [ite_true,sub_self]
      exact ⟨by positivity,trivial⟩
    rw [ite_eq_right aim] at a
    have q := (eq_div_iff (by positivity : (p:ℝ)+2 ≠ 0)).mpr a
    rw [ite_eq_right aim,q,← logb_inv]
    have d : 0 < 1-1/((p:ℝ)+2) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    have f : 0 < 1-2*(1/((p:ℝ)+2)) := by
      rw [← mul_div_assoc]
      exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      constructor
    · exact d
    · rw [← logb_div (by positivity) d.ne']
      congr 1
      rw [div_eq_iff d.ne',inv_mul_eq_div,eq_div_iff f.ne']
      field_simp
      ring
    · positivity
    · rw [← logb_div (by positivity) (by positivity)]
      congr 1
      rw [div_eq_iff (by positivity),inv_mul_eq_div,eq_div_iff f.ne']
      field_simp
      ring
  simp [e]

theorem cost (b : Bool) (i : Fin 3) :
    -logb 2 (P.factor i b) ≤ if b then toll r else 0 := by
  have big : (2:ℝ) ≤ p := by exact_mod_cast mch.large
  have hp : (0:ℝ) < p := by linarith
  rw [mch.factor]
  split
  · cases b
    · simp only [Bool.false_eq_true,ite_false,neg_nonpos]
      exact logb_nonneg (by norm_num) ((le_div_iff₀ hp).mpr (by linarith))
    simp only [ite_true,one_div,logb_inv,neg_neg]
    exact logb_le_logb_of_le (by norm_num) hp
      (by linarith [show (p:ℝ) ≤ 2*r by exact_mod_cast mch.small])
  cases b <;> simp [toll_nonneg]

end Touch
end ThinMatmul.Border.Paired
