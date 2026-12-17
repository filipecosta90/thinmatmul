import RefreshPair
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}
open Finset

def wordProb (Z : Fin 3 → ℝ) (s : List (Fin 3)) := (s.map Z).prod

def words : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | m+1 => (univ ×ˢ words m).image (fun p => p.1::p.2)

theorem word_length (e : s ∈ words m) : s.length = m := by
  induction m generalizing s with
  | zero => simp [words] at e;subst s;rfl
  | succ n ih =>
    obtain ⟨⟨a,b⟩,u,rfl⟩ := mem_image.mp e
    exact congrArg Nat.succ (ih (mem_product.mp u).2)

theorem draws_eq (Z : Fin 3 → ℝ) (F : List (Fin 3) → ℝ) (m : ℕ) :
    draws Z m F = ∑ s ∈ words m, wordProb Z s*F s := by
  induction m generalizing F with
  | zero => simp [words,wordProb,draws]
  | succ n ih =>
    rw [draws,words,sum_image (by
      rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h
      simp at h
      exact Prod.ext h.1 h.2),sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [ih,Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp [wordProb,mul_assoc]

open scoped Classical in
def typical (Z : Fin 3 → ℝ) (m : ℕ) := (words m).filter (matchesCount Z m)

theorem positive_word {Z : Fin 3 → ℝ} (hz : Valid Z) (s : List (Fin 3)) :
    0 ≤ wordProb Z s := by
  apply List.prod_nonneg
  intro a e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
  exact hz.1 _

theorem normal_words {Z : Fin 3 → ℝ} (hz : Valid Z) (m : ℕ) :
    1 ≤ (2*((m:ℝ)+1))^2 * ∑ s ∈ typical Z m, wordProb Z s := by
  classical
  obtain ⟨a,b,g,h⟩ := modal hz m
  let F : ℕ → ℕ → ℝ := fun i j => if i=a ∧ j=b then 1 else 0
  have e := h F (by intros;unfold F;split <;> norm_num)
  rw [show F a b = 1 by simp [F],draws_eq] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [typical,sum_filter]
  refine sum_le_sum fun w m' => ?_
  unfold F
  split
  next p =>
    rw [ite_eq_left (g w (word_length m') p.1 p.2),mul_one]
  next =>
    rw [mul_zero]
    split
    · exact positive_word hz _
    · exact le_rfl

end
end ThinMatmul.Border.Refresh
