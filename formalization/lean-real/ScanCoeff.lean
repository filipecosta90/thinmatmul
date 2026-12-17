import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import ScanRun

set_option autoImplicit false

/-! Coefficient evaluation in the polynomial clause of Lemma A.1. -/
namespace ThinMatmul.SharedScan
open Polynomial

variable {K : Type} [Field K] {m j d D : ℕ}

/-- Only the first D+1 coefficients of the new factor can contribute. -/
theorem layer_coeff (A v : Fin m → K[X]) (hA : ∀ i, (A i).natDegree ≤ D) (k : ℕ) :
    (∑ i, A i * v i).coeff k =
      ∑ i, ∑ l ∈ Finset.range (D+1),
        if l ≤ k then (A i).coeff l * (v i).coeff (k-l) else 0 := by
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr_of_eq_on_inter
  · intro l _ hl
    have lt : (A i).natDegree < l := (hA i).trans_lt
      (by simp only [Finset.mem_range] at hl; omega)
    simp [coeff_eq_zero_of_natDegree_lt lt]
  · intro l _ hl
    exact ite_eq_right (by simp only [Finset.mem_range] at hl; omega)
  · intro l hl _
    exact (ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).symm

theorem layer_degree (A v : Fin m → K[X]) (hA : ∀ i, (A i).natDegree ≤ D)
    (hv : ∀ i, (v i).natDegree ≤ j*D) :
    (∑ i, A i * v i).natDegree ≤ (j+1)*D := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  rw [Nat.succ_mul,Nat.add_comm (j*D)]
  exact Nat.add_le_add (hA i) (hv i)

/-- Evaluate R rows at all output degrees, with one multiplication and
one addition for every input column and every possible factor degree.
The count includes the positions skipped by the test l ≤ k. -/
def layerWork (m R D j : ℕ) := R*((j+1)*D+1)*m*(D+1)*2

theorem layer_work (m R D j : ℕ) :
    layerWork m R D j ≤ m*(2*R*(D+1)^2)*(j+1) := by
  have count : (j+1)*D+1 ≤ (j+1)*(D+1) := by rw [Nat.mul_succ]; omega
  unfold layerWork
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left R count)))).trans ?_
  exact le_of_eq (by simp only [pow_two,mul_assoc,mul_left_comm,mul_comm])

/-- The full tensor row has at most dD+1 coefficients to recover. -/
theorem tensor_degree {I : Fin d → Type} (A : ∀ i, I i → Fin m → K[X])
    (r : ∀ i, I i) (x : (Fin d → Fin m) → K) (hA : ∀ i a b, (A i a b).natDegree ≤ D) :
    (∑ z : Fin d → Fin m, (∏ i, A i (r i) (z i)) * C (x z)).natDegree ≤ d*D := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.add_zero]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, D := Finset.sum_le_sum (fun i _ => hA i (r i) (z i))
    _ = d*D := by simp

end ThinMatmul.SharedScan

/-! Polynomial scans use a single field-valued packet encoder.
Only the output coefficient being recovered changes. -/
namespace ThinMatmul.SharedScan
open Polynomial PacketRecovery

theorem encode_coeff {d m w D : ℕ} {K : Type} [Field K] {I : Fin d → Type}
    (E : Encoder w d D)
    (A : ∀ i, I i → Fin m → K[X]) (r : ∀ i, I i)
    (X : Fin w → (Fin d → Fin m) → K) (s : Symbol d D) (k : ℕ) :
    (evaluate A r (fun z => C (E.eval (fun j => X j z) s))).coeff k =
      E.eval (fun j => (evaluate A r (fun z => C (X j z))).coeff k) s := by
  refine E.commute (fun x => (evaluate A r (fun z => C (x z))).coeff k) ?_ ?_ X s
  · simp [evaluate]
  · intro x y
    simp only [map_add,evaluate_add,coeff_add]

end ThinMatmul.SharedScan

/-! Coefficient formula and degree bound at every depth, including
the rows discarded by the guard. -/
namespace ThinMatmul.SharedScan
open Polynomial

noncomputable def mult {d m : ℕ} {I : Fin d → Type} {K : Type} [CommRing K]
    (A : ∀ i, I i → Fin m → K) (i : Fin d) (v : Fin m → K) (r : I i) :=
  ∑ t, A i r t * v t

variable {d m D : ℕ} {I : Fin d → Type} {K : Type} [Field K]
  (hd : 0 < d) (s : ∀ i, I i → ℝ) (A : ∀ i, I i → Fin m → K[X])
  (hA : ∀ i a b, (A i a b).natDegree ≤ D) (a : ℕ) (x : (Fin d → Fin m) → K)
  (j : ℕ) (r : ∀ i, I i) (c : Fin d → Fin m)

include hA

theorem scan_degree :
    (scan hd s (mult A) a (fun z => C (x z)) j r c).natDegree ≤ j*D := by
  induction j generalizing c with
  | zero => simp [scan]
  | succ j ih =>
    simp only [scan]
    split
    · exact layer_degree _ _ (hA _ _) (fun t => ih (Function.update c _ t))
    · simp

theorem scan_coeff (k : ℕ) :
    (scan hd s (mult A) a (fun z => C (x z)) (j+1) r c).coeff k =
      let i := axis hd (a+j)
      if 0 ≤ ∑ u ∈ axes hd a j, s u (r u) then
        ∑ t, ∑ l ∈ Finset.range (D+1), if l ≤ k then
          (A i (r i) t).coeff l *
            (scan hd s (mult A) a (fun z => C (x z)) j r (Function.update c i t)).coeff (k-l)
          else 0
      else 0 := by
  simp only [scan]
  split
  · exact layer_coeff _ _ (hA _ _) k
  · simp

end ThinMatmul.SharedScan
