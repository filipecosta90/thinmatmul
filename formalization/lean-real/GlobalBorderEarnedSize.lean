import BoundaryPair

/-! Monotonicity of the expected reward for a valid list of moves. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Paired

variable {jobs : Tail.Jobs}

theorem probabilities (ok : ∀ d ∈ jobs, 0<d.1 ∧ 2*d.1≤1) :
    ∀ z ∈ Tail.moves jobs, Tail.Good (1/2) z := by
  induction jobs with
  | nil => simp [Tail.moves]
  | cons d jobs ih =>
    obtain ⟨x,b⟩ := d
    intro z hz
    rw [Tail.moves,List.mem_append] at hz
    rcases hz with hz|hz
    · exact ih (fun d h => ok d (by simp [h])) z hz
    · have h := ok (x,b) (by simp)
      exact (Tail.local_pair b h.1 h.2 (by unfold Tail.Range; norm_num : Tail.Range (1/2)) z hz).1

theorem run_le {l : List Tail.Move} {f g : Tail.Test}
    (ok : ∀ z ∈ l, Tail.Good (1/2) z) (h : ∀ w : List Bool, w.length=l.length → f w ≤ g w) :
    Tail.run (1/2) l f ≤ Tail.run (1/2) l g := by
  induction l generalizing f g with
  | nil => exact h [] rfl
  | cons a l ih =>
    simp only [List.forall_mem_cons] at ok
    rw [Tail.run,Tail.run]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih ok.2 (fun w hw => h _ (by simp [hw])))
      (sub_nonneg.mpr ok.1.2.1.le)) (mul_le_mul_of_nonneg_left
        (ih ok.2 (fun w hw => h _ (by simp [hw]))) ok.1.1.le)

end ThinMatmul.Border.Paired
