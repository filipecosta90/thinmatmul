import ScanGeneral

/-! Lemma 3.2, the two tests for rows at a group boundary. The center
uses digits starting at zero. Subtracting one from every digit and from
their mean leaves the test unchanged. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Finset SharedScan Polynomial
noncomputable section

variable {m d : ℕ} {ε : ℝ}

def centered (i : Fin m) : ℝ := (i.val:ℝ) - ((m:ℝ)-1)/2

theorem centered_sum (m : ℕ) : ∑ i : Fin m, centered i = 0 := by
  have rev : ∀ i : Fin m, centered (Fin.revPerm i) = -centered i := by
    intro i
    change centered (Fin.rev i) = _
    rw [centered, centered, Fin.val_rev, Nat.cast_sub (show i.val+1 ≤ m from i.isLt)]
    push_cast
    ring
  have h := Equiv.sum_comp (Fin.revPerm (n := m)) centered
  simp only [rev, sum_neg_distrib] at h
  linarith

def grade (r : Fin d → Fin m) := ∑ j, centered (r j)

def test (ε t σ : ℝ) (i : Fin m) := t*(σ*centered i - ε/2)

/-- An explicit small tilt works for the upper and lower tails.
The linear term has negative mean and absorbs the quadratic remainder. -/
theorem tilts (hm : 0 < m) (he : 0 < ε) :
    ∃ t ρ : ℝ, 0 < t ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ σ : ℝ, |σ| = 1 →
      (∀ i : Fin m, test ε t σ i ≤ 1) ∧
      (∑ i : Fin m, Real.exp (test ε t σ i)) ≤ ρ * m ∧
      t*ε/2 ≤ 1 := by
  let B : ℝ := m+ε
  have hB : 0 < B := by unfold B; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  let t := min (1/B) (ε/(4*B^2))
  have ht : 0 < t := by unfold t; positivity
  have small : t*B ≤ 1 := (le_div_iff₀ hB).mp (min_le_left ..)
  have tiny : t*(4*B^2) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have eps : t*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show ε ≤ B by unfold B; linarith) ht.le).trans small
  refine ⟨t,1-t*ε/4,ht,by linarith,by nlinarith,?_⟩
  intro σ hσ
  have bound : ∀ i : Fin m, |test ε t σ i| ≤ t * B := by
    intro i
    rw [test, abs_mul, abs_of_pos ht]
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply (abs_sub _ _).trans
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (show 0 ≤ ε/2 by positivity)]
    have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
    have p : |centered i| ≤ m := by
      rw [abs_le, centered]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
    unfold B
    linarith
  refine ⟨fun i => ((le_abs_self _).trans (bound i)).trans small,?_,by linarith⟩
  calc
    _ ≤ ∑ i : Fin m, (1-t*ε/4 + (t*σ) * centered i) := by
      apply sum_le_sum
      intro i _
      have u := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ((bound i).trans small))).2
      have v : (test ε t σ i)^2 ≤ (t*B)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (bound i) _
      have w : (t*B)^2 ≤ t*ε/4 := by
        linarith only [mul_le_mul_of_nonneg_left tiny ht.le]
      have e := u.trans (v.trans w)
      nth_rw 2 [test] at e
      linarith only [e]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, centered_sum, sum_const, card_univ, Fintype.card_fin]
      simp [mul_comm]

theorem test_iff (r : Fin d → Fin m) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    (d:ℝ)*(t*ε/2) ≤ ∑ j, test ε t σ (r j) ↔ ε*d ≤ σ * grade r := by
  simp only [test, grade, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ ht
    linarith
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h ht.le]

end
end ThinMatmul.SectionThree
