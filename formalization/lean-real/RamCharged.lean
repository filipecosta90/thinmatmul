import RamMetered
import RamRegistered

/-! Choose one table first, then pay for its measured passes by
choosing the tensor power. No user-supplied cost exponent occurs in
these two statements. -/
namespace ThinMatmul.WordRAM
variable {A B γ X : ℝ}

theorem charged_times (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) :
    ∃ (src : Supplier) (D t : ℕ), 0 < t ∧ src.Registered ∧
      ∀ X : ℝ, 0 ≤ X → Metered src D t src.data.bill A B γ X := by
  obtain ⟨s,D,orders⟩ := stable_orders ha hb hg gap
  obtain ⟨G,k,h⟩ := s.data.fits
  have pos : 0 < k+4 := by omega
  refine ⟨s,D,k+4,pos,s.registered,fun X hx => ?_⟩
  exact (timed ha hb hg gap hx (κ:=k) le_rfl G s D (orders _ G pos)).debit h

/-- In the square outer case a single table and the very same power
and budget work simultaneously for both orientations. -/
theorem both_charged (hg : 0 ≤ γ) (gap : γ < 1/2) :
    ∃ (src : Supplier) (D t : ℕ), 0 < t ∧ src.Registered ∧
      ∀ X : ℝ, 0 ≤ X → Metered src D t src.data.bill 1 1 γ X ∧
        Last.Metered src D t src.data.bill γ X := by
  have small : γ < 1*1/(1+1) := by norm_num;exact gap
  obtain ⟨s,D,orders⟩ := stable_orders zero_lt_one zero_lt_one hg small
  obtain ⟨G,k,h⟩ := s.data.fits
  have pos : 0 < k+4 := by omega
  refine ⟨s,D,k+4,pos,s.registered,fun X hx => ⟨?_,?_⟩⟩
  · exact (timed zero_lt_one zero_lt_one hg small hx (κ:=k) le_rfl G s D (orders _ G pos)).debit h
  · exact (Last.timed hg gap hx (κ:=k) le_rfl G s D (orders _ G pos)).debit h

end ThinMatmul.WordRAM
