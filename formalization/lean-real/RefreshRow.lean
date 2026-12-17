import RefreshCuts
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}

theorem complete {l : List ℕ} (len : l.length=a+1) (sum : l.sum=m+1)
    (pos : ∀ i ∈ l, 0 < i) : l ∈ parts m a := by
  induction m generalizing l a with
  | zero =>
    cases l with
    | nil => simp at len
    | cons j w =>
      have jp := pos j (by simp)
      simp only [List.sum_cons] at sum
      have t : w=[] := by
        cases w with
        | nil => rfl
        | cons v u =>
          have vp := pos v (by simp)
          rw [List.sum_cons] at sum
          omega
      subst w
      simp at sum len
      subst j a
      simp [parts]
  | succ m ih =>
    cases l with
    | nil => simp at len
    | cons j w =>
      have jp := pos j (by simp)
      have good : ∀ i ∈ w, 0 < i := fun i p => pos i (by simp [p])
      simp only [List.sum_cons] at sum
      simp only [List.length_cons] at len
      by_cases small : j = 1
      · subst j
        cases a with
        | zero =>
          have h : w=[] := List.length_eq_zero_iff.mp (by omega)
          simp [h] at sum
        | succ a =>
          rw [parts]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,
            ih (by omega) (by omega) good,rfl⟩)
      have e : j::w ∈ (parts m a).image bump := by
        refine Finset.mem_image.mpr ⟨(j-1)::w,ih (by rw [List.length_cons];omega)
          (by rw [List.sum_cons];omega) ?_,?_⟩
        · simp only [List.mem_cons,forall_eq_or_imp]
          exact ⟨by omega,good⟩
        · simp [bump,Nat.sub_add_cancel jp]
      cases a with
      | zero => exact e
      | succ a => rw [parts];exact Finset.mem_union_left _ e

def rows (m a : ℕ) : Finset (List ℕ) := match m,a with
  | 0,0 => {[]}
  | m+1,a+1 => parts m a
  | _,_ => ∅

theorem row_iff {l : List ℕ} :
    l ∈ rows m a ↔ l.length=a ∧ l.sum=m ∧ ∀ i ∈ l, 0 < i := by
  cases m <;> cases a
  · simp [rows];rintro rfl;simp
  · simp only [rows,Finset.notMem_empty, false_iff]
    rintro ⟨e,f,g⟩
    cases l with
    | nil => simp at e
    | cons i w =>
      have h := g i (by simp)
      rw [List.sum_cons] at f
      omega
  · simp [rows];rintro rfl;simp
  · exact ⟨members,fun ⟨e,f,g⟩ => complete e f g⟩

end
end ThinMatmul.Border.Refresh
