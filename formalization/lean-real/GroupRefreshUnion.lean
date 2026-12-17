import GroupRefreshSlice
import Mathlib.Data.Fintype.Prod

/-! A union bound over all the intervals, including the empty prefix.
The number of group boundaries need not be bounded separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {ts : List ℝ} {C : ℝ} {r n ℓ : ℕ}

abbrev TestIndex (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin 3

def Uniform (z : Fin 3 → ℝ) (C : ℝ) (r ℓ n : ℕ)
    (ts : List ℝ) (o : Fin 3) (w : Path) :=
  ∀ a : TestIndex n, Within z C r ℓ a.1 a.2.1 a.2.2 ts o w

theorem expect_sum {A : Type} (hz : Valid z) (ts : List ℝ)
    (q : Finset A) (f : A → Path → ℝ) :
    expect z ts (fun w => ∑ i ∈ q, f i w) = ∑ i ∈ q, expect z ts (f i) := by
  classical
  induction q using Finset.induction_on with
  | empty => simp [expect_const hz]
  | insert i q hi ih =>
    simp only [Finset.sum_insert hi]
    rw [expect_add _ _ (f i) (fun w => ∑ j ∈ q, f j w),ih]

theorem union_failure {A : Type} [Fintype A] (hz : Valid z) (ht : Ready ts)
    (p : A → Path → Prop) {B : ℝ} (h : ∀ a, expect z ts (fun w => flag (¬p a w)) ≤ B) :
    expect z ts (fun w => flag (¬∀ a, p a w)) ≤ Fintype.card A*B := by
  let f := fun a w => flag (¬p a w)
  calc
    _ ≤ expect z ts (fun w => ∑ a, f a w) := by
      apply expect_mono hz ht
      intro w _
      by_cases all : ∀ a, p a w
      · rw [flag_false (not_not.mpr all)]
        exact Finset.sum_nonneg (fun a _ => flag_nn _)
      rw [flag_true all]
      obtain ⟨a,bad⟩ := not_forall.mp all
      exact (flag_true bad).symm.le.trans (Finset.single_le_sum
        (f:=fun j => f j w) (fun j _ => flag_nn _) (Finset.mem_univ a))
    _ = ∑ a, expect z ts (f a) := expect_sum hz ts _ f
    _ ≤ ∑ _ : A, B := Finset.sum_le_sum (fun a _ => h a)
    _ = _ := by simp

theorem fail_scale (hl : 1≤ℓ) (hn : n ≤ 2^ℓ) :
    (Fintype.card (TestIndex n):ℝ)*(8*exp (-(48*(ℓ:ℝ)))) ≤ (2:ℝ)^(-(19*(ℓ:ℝ))) := by
  have p : (n:ℝ)+1 ≤ 2^(ℓ+1) := by
    exact_mod_cast (show n+1 ≤ 2^(ℓ+1) by
      have := Nat.two_pow_pos ℓ
      rw [Nat.pow_succ]
      omega)
  have card : (Fintype.card (TestIndex n):ℝ)*8 ≤ (2:ℝ)^(2*ℓ+7) := by
    simp only [TestIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    norm_num
    calc
      _ = 24*((n:ℝ)+1)^2 := by ring
      _ ≤ 32*((2:ℝ)^(ℓ+1))^2 :=
        mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) p _) (by positivity) (by norm_num)
      _ = _ := by
        rw [← pow_mul,show 2*ℓ+7=(ℓ+1)*2+5 by omega,pow_add]
        ring
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right card (exp_pos _).le).trans ?_
  rw [← rpow_natCast] -- cast the exponent from naturals
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      ← exp_add,exp_le_exp]
  push_cast
  have el : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
  linarith only [el,mul_le_mul_of_nonneg_right log_two_window.2
    (by positivity : 0≤21*(ℓ:ℝ)+7)]

theorem uniform_failure (hz : Valid z) (hc : 4096 ≤ C) (hr : 2 ≤ r) (hl : 1≤ℓ)
    (hn : n ≤ 2^ℓ) (q : StepRange r ts) (o : Fin 3) :
    expect z ts (fun w => flag (¬Uniform z C r ℓ n ts o w)) ≤ (2:ℝ)^(-(19*(ℓ:ℝ))) :=
  (union_failure hz (q.ready hr)
    (fun a : TestIndex n => Within z C r ℓ a.1 a.2.1 a.2.2 ts o)
    (fun _ => slice_failure hz hc hr q ℓ _ _ _ o)).trans (fail_scale hl hn)

end ThinMatmul.Border.Refresh
