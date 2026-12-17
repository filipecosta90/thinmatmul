import GradeLaw
import RationalStopTests

/-! A digit of length s has bias in (1/s)ℤ. The size of an array
clears every centered grade within it, even with repeated rows. -/
set_option autoImplicit false
namespace ThinMatmul.BudgetTransfer
open GradedMoments

private theorem digit_integer (a : Digit ℝ) (flag : Bool) :
    ∃ z : ℤ, (a.letters.length:ℝ)*values a flag = (z:ℝ) := by
  cases flag
  · refine ⟨-(a.letters.countP id : ℤ),?_⟩
    simp [values,a.balance]
  · refine ⟨(a.letters.length : ℤ)-a.letters.countP id,?_⟩
    simp [values,mul_sub,a.balance]

private theorem cleared (ds : List (Digit ℝ)) (x : ℝ) (h : x ∈ outcomes ds) :
    ∃ z : ℤ, ((outcomes ds).length:ℝ)*x = (z:ℝ) := by
  induction ds generalizing x with
  | nil => simp [outcomes] at h; exact ⟨0,by simp [h]⟩
  | cons a ds ih =>
    obtain ⟨flag,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    obtain ⟨z,hz⟩ := ih _ hy
    obtain ⟨u,hu⟩ := digit_integer a flag
    refine ⟨a.letters.length*z+(outcomes ds).length*u,?_⟩
    rw [outcomes_size]
    push_cast
    rw [← hz,← hu]
    ring

private theorem cleared_den {q : ℚ} {k : ℕ} (hk : 0 < k)
    (h : ∃ z : ℤ, (k:ℝ)*(q:ℝ) = (z:ℝ)) : q.den ≤ k := by
  obtain ⟨z,hz⟩ := h
  have e : (k:ℚ)*q = (z:ℚ) := by exact_mod_cast hz
  have eq : q = Rat.divInt z k := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]
    exact (eq_div_iff (by positivity)).mpr (mul_comm q _ |>.trans e)
  rw [eq]
  exact Nat.le_of_dvd hk (by exact_mod_cast Rat.den_dvd z (k:ℤ))

theorem GradeLaw.denominator {S : Type} {b : WindowPower.Band S ℚ} {n d C : ℕ}
    {rows : List S} (h : GradeLaw n d C (RationalStop.real b) rows) (i : S) (hi : i ∈ rows) :
    (b.grade i).den ≤ rows.length := by
  induction h with
  | zero l z =>
    have eq : b.grade i = 0 := by
      have e : ((b.grade i:ℚ):ℝ) = 0 := z i hi
      exact_mod_cast e
    rw [eq]
    exact List.length_pos_of_mem hi
  | array l ds _ _ law =>
    have mem := law.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have size := law.length_eq
    rw [List.length_map] at size
    rw [size]
    exact cleared_den (List.length_pos_of_mem mem) (cleared ds _ mem)
  | append _ _ left right =>
    rw [List.length_append]
    exact (List.mem_append.mp hi).elim (fun e => (left e).trans (Nat.le_add_right _ _))
      (fun e => (right e).trans (Nat.le_add_left _ _))
  | perm _ eq ih => rw [← eq.length_eq]; exact ih (eq.mem_iff.mpr hi)

end ThinMatmul.BudgetTransfer
