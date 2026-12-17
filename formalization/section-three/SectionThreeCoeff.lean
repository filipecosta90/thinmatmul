import SectionThreeBasis

/-! Preserving the coefficient of the original tensor through perturbation,
common scaling, powering and the final expansion into scalar products. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Polynomial Border
variable {K : Type} [Field K] {R m d a h : ℕ} {J L : Type}

/-- Perturbing only the first factor changes no coefficients through h.
The common row multiplier shifts the target from h to a+h. -/
theorem scaled {A B : Fin R → K[X]} {Q : K[X]} (hq : Lead a Q 1)
    (agree : ∀ i, Agree (h+1) (B i) (A i)) (y z : Fin R → K[X]) {t : K}
    (seed : Lead h (∑ i, A i * y i * z i) t) :
    Lead (a+h) (∑ i, (Q * B i) * y i * z i) t := by
  have copy : Agree (h+1) (∑ i, B i*y i*z i) (∑ i, A i*y i*z i) := by
    apply Agree.sum
    intro i
    simpa only [mul_comm,mul_assoc,mul_left_comm] using ((agree i).mul (y i)).mul (z i)
  have keep : Lead h (∑ i, B i*y i*z i) t := copy.trans seed
  simpa only [Finset.mul_sum,mul_assoc,one_mul] using hq.mul keep

theorem leading_product (f : Fin d → K[X]) (g : Fin d → K) (ok : ∀ i, Lead h (f i) (g i)) :
    Lead (h*d) (∏ i, f i) (∏ i, g i) := by
  induction d with
  | zero => simpa using (Lead.exact (1:K))
  | succ d ih =>
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Nat.mul_succ,Nat.add_comm]
    exact (ok 0).mul (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => ok i.succ))

/-- There is one term for each word of length d, independently of the
basis that will be used to evaluate the word's first factor. -/
theorem tensor_lead {A B : Fin R → Fin m → K[X]} {Q : K[X]} (hq : Lead a Q 1)
    (agree : ∀ i j, Agree (h+1) (B i j) (A i j))
    (Y : J → Fin R → K[X]) (Z : L → Fin R → K[X]) {t : Fin m → J → L → K}
    (seed : ∀ i j k, Lead h (∑ w, A w i * Y j w * Z k w) (t i j k))
    (x : Fin d → Fin m) (y : Fin d → J) (z : Fin d → L) :
    Lead ((a+h)*d)
      (∑ w : Fin d → Fin R, (∏ i, Q * B (w i) (x i)) * (∏ i, Y (y i) (w i)) *
        (∏ i, Z (z i) (w i))) (∏ i, t (x i) (y i) (z i)) := by
  have per (i : Fin d) := scaled hq (fun w => agree w (x i)) (Y (y i)) (Z (z i))
    (seed (x i) (y i) (z i))
  have result := leading_product _ _ per
  rw [Fintype.prod_sum] at result
  simpa only [Finset.prod_mul_distrib] using result

/-- Triple coefficient convolution for one term. For fixed h the
summation has at most (h+1)² slots. -/
theorem triple (x y z : K[X]) (h : ℕ) :
    (x*y*z).coeff h =
      ∑ i ∈ Finset.range (h+1), ∑ j ∈ Finset.range (h-i+1),
        x.coeff i * y.coeff j * z.coeff (h-i-j) := by
  rw [mul_assoc,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  change x.coeff i * (y*z).coeff (h-i) = _
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

/-- At every degree, the full first coefficient is the same sum of
first forms, with each path multiplier attached to the second factor. -/
theorem extract {W F : Type} [Fintype W] (support : W → Finset F)
    (b : W → K[X]) (left : F → K[X]) (path : W → F → K[X]) (y z : W → K[X])
    (expand : ∀ w, b w = ∑ e ∈ support w, path w e * left e)
    {t : K} (ok : Lead h (∑ w, b w * y w * z w) t) :
    t = ∑ w, ∑ e ∈ support w, ∑ i ∈ Finset.range (h+1), ∑ j ∈ Finset.range (h-i+1),
      (left e).coeff i * (path w e * y w).coeff j * (z w).coeff (h-i-j) := by
  have eq := ok.coeff h le_rfl
  rw [ite_eq_left rfl] at eq
  rw [← eq,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro w _
  rw [expand,Finset.sum_mul,Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_comm (path w e),mul_assoc (left e),triple]

end ThinMatmul.SectionThree
