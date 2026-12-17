import RefreshTrials
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
open TiltBinomial

theorem trials_nonneg {f : ℕ → ℝ} (hp : 0 ≤ p) (up : p ≤ 1)
    (non : ∀ i ≤ m, 0 ≤ f i) : 0 ≤ trials p m f :=
  (trials_const p m 0).symm.le.trans (trials_mono hp up non)

theorem point {f : ℕ → ℝ} (hp : 0 ≤ p) (up : p ≤ 1)
    (non : ∀ i ≤ m, 0 ≤ f i) (fit : a ≤ m) :
    weight m p a * f a ≤ trials p m f := by
  induction m generalizing a f with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp [trials,weight]
  | succ m ih =>
    have d := sub_nonneg.mpr up
    have s : ∀ i ≤ m, 0 ≤ f i := fun i h => non i (by omega)
    have t : ∀ i ≤ m, 0 ≤ f (i+1) := fun i h => non (i+1) (by omega)
    rw [trials]
    cases a with
    | zero =>
      have e := mul_le_mul_of_nonneg_left (ih s (Nat.zero_le _)) d
      have h := mul_nonneg hp (trials_nonneg hp up t)
      simpa [weight,pow_succ,mul_assoc,mul_left_comm,mul_comm] using e.trans
        (le_add_of_nonneg_left h)
    | succ a =>
      have x := mul_le_mul_of_nonneg_left (ih t (by omega : a ≤ m)) hp
      by_cases e : a=m
      · subst a
        have u := mul_nonneg d (trials_nonneg hp up s)
        apply le_trans _ (x.trans (le_add_of_nonneg_right u))
        simp [weight,pow_succ,mul_assoc,mul_comm]
      have y := mul_le_mul_of_nonneg_left (ih s (by omega : a+1 ≤ m)) d
      apply le_trans _ (add_le_add x y)
      rw [weight,weight,weight,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,
        show m-a = m-(a+1)+1 by omega,pow_succ,pow_succ]
      exact le_of_eq (by ring)

theorem left (hp : 0 ≤ p) (up : p ≤ 1/2) (m : ℕ) :
    ∃ a ≤ m, |(a:ℝ)-m*p| ≤ 1 ∧
      ∀ f : ℕ → ℝ, (∀ i ≤ m, 0 ≤ f i) →
        f a ≤ (2*((m:ℝ)+1))*trials p m f := by
  let a := ⌊(m:ℝ)*p⌋₊
  have mp : 0 ≤ (m:ℝ)*p := by positivity
  have b : (a:ℝ) ≤ m*p := Nat.floor_le mp
  have c : (m:ℝ)*p < a+1 := Nat.lt_floor_add_one _
  have fit : a ≤ m := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α:=ℝ) m])
  refine ⟨a,fit,by rw [abs_le];constructor <;> linarith,?_⟩
  intro f non
  have lo : 1 ≤ ((m:ℝ)+1)*(2*weight m p a) := by
    rcases hp.eq_or_lt with h|h
    · subst p
      simp [a,weight]
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    · exact lower fit h up b c
  have e := mul_le_mul_of_nonneg_right lo (non a fit)
  have h := point hp (by linarith) non fit
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (m:ℝ)+1 by positivity)]

end
end ThinMatmul.Border.Refresh
