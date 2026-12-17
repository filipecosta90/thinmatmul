import RefreshMarks
import RefreshBound
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}

variable {Z : Fin 3 → ℝ}

theorem mix (hz : Valid Z) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧
      Z 0 = p ∧ Z 1 = (1-p)*q ∧ Z 2 = (1-p)*(1-q) := by
  have h := hz.2
  rw [Fin.sum_univ_three] at h
  have a := hz.1 0
  have b := hz.1 1
  have c := hz.1 2
  by_cases p : Z 0=1
  · exact ⟨1,0,by norm_num,le_rfl,le_rfl,zero_le_one,p,by linarith,by linarith⟩
  have t : 0 < 1-Z 0 := by
    have : Z 0 ≤ 1 := by linarith
    exact sub_pos.mpr (lt_of_le_of_ne this p)
  refine ⟨Z 0,Z 1/(1-Z 0),a,by linarith,div_nonneg b t.le,(div_le_iff₀ t).mpr (by linarith),
    rfl,?_,?_⟩
  · rw [mul_div_cancel₀ _ t.ne']
  · rw [mul_sub,mul_div_cancel₀ _ t.ne']
    linarith

def matchesCount (Z : Fin 3 → ℝ) (m : ℕ) (s : List (Fin 3)) :=
  ∀ i, |(s.count i:ℝ)-m*Z i| ≤ 3

theorem modal (hz : Valid Z) (m : ℕ) :
    ∃ a b : ℕ,
      (∀ w : List (Fin 3), w.length=m → w.count 0=a → w.count 1=b → matchesCount Z m w) ∧
      ∀ F : ℕ → ℕ → ℝ, (∀ a b, 0 ≤ F a b) →
        F a b ≤ (2*((m:ℝ)+1))^2*draws Z m (fun w => F (w.count 0) (w.count 1)) := by
  obtain ⟨p,q,hp,up,hq,uq,u,v,w⟩ := mix hz
  obtain ⟨a,al,ea,wa⟩ := mode hp up m
  obtain ⟨b,_,eb,wb⟩ := mode hq uq (m-a)
  rw [Nat.cast_sub al] at eb
  refine ⟨a,b,?_,?_⟩
  · intro s len c d
    have bb : |(b:ℝ)-m*Z 1| ≤ 2 := by
      rw [v,abs_le]
      have e := abs_le.mp ea
      constructor <;> linarith [mul_le_mul_of_nonneg_right e.1 hq,
        mul_le_mul_of_nonneg_right e.2 hq,abs_le.mp eb]
    have f := hz.2
    rw [Fin.sum_univ_three] at f
    have size : (a:ℝ)+b+s.count 2=m := by
      have e := (sort s).length_eq
      simp only [ordered,List.length_append,List.length_replicate,c,d,len] at e
      exact_mod_cast e.symm
    intro i
    fin_cases i
    · change |(s.count 0:ℝ)-m*Z 0| ≤ 3
      rw [c,u];exact ea.trans (by norm_num)
    · change |(s.count 1:ℝ)-m*Z 1| ≤ 3
      rw [d];exact bb.trans (by norm_num)
    · change |(s.count 2:ℝ)-m*Z 2| ≤ 3
      rw [abs_le]
      rw [← u] at ea
      constructor <;> linarith [abs_le.mp ea,abs_le.mp bb,congrArg (fun x => (m:ℝ)*x) f]
  · intro F pos
    rw [splitDraws hp up u v w]
    have h (i : ℕ) : 0 ≤ trials q (m-i) (F i) := trials_nonneg hq uq (fun j _ => pos i j)
    have x := wa (fun j => trials q (m-j) (F j)) (fun j _ => h j)
    refine (wb (F a) (fun i _ => pos a i)).trans ?_
    rw [sq,mul_assoc (2*((m:ℝ)+1)) (2*((m:ℝ)+1))]
    exact mul_le_mul (by gcongr;exact Nat.sub_le ..) x (h a) (by positivity)

end
end ThinMatmul.Border.Refresh
