import ScanBill

set_option autoImplicit false

/-! Shared scans, Lemma A.1. The encoder is independent of the matrices,
the coefficient field and the batch count. Both bounds include decoding. -/
namespace ThinMatmul.SharedScan
open Polynomial Transpose
open scoped Classical
noncomputable section

variable {d m : ℕ} {I : Fin d → Type} [∀ i, Fintype (I i)] {γ R ρ : ℝ}

theorem general (hd : 0 < d) (hm : 0 < m) (s : ∀ i, I i → ℝ)
    (hp : 0 < ρ) (hs : ρ < 1) (hg : 0 < γ) (hr : γ ≤ R)
    (cap : ∀ i r, s i r ≤ R) (mass : ∀ i, (∑ r, Real.exp (s i r)) ≤ ρ * m) :
    (selected s γ : ℝ) ≤ (ρ * m * Real.exp (-γ)) ^ d ∧
    ∃ b : Pack d (γ/R), ∀ B ≥ d,
      (∀ (K : Type) [CommRing K] (A : ∀ i, I i → Fin m → K)
          (N : ∀ i, Network K (Fin m) (I i)) (L : ℕ), 1 ≤ L →
        applies A (fun i => (N i).eval) → (∀ i, (N i).cost ≤ m*L) →
        (bill hd s m B γ b (fun i _ => (N i).cost) 1 : ℝ) ≤
          40000 * B * (m:ℝ)^d * L * R / ((1-ρ)^2 * γ) ∧
        ∀ r : ∀ i, I i, (d:ℝ)*γ ≤ ∑ i, s i (r i) →
          Reads (B := B) hd hm s b A (fun i => (N i).eval) r) ∧
      (∀ (K : Type) [Field K] (A : ∀ i, I i → Fin m → K[X]) (M D : ℕ),
        (∀ i, Fintype.card (I i) ≤ M) → (∀ i r j, (A i r j).natDegree ≤ D) →
        (bill hd s m B γ b (fun i j => layerWork m (Fintype.card (I i)) D j) (d*D+1) : ℝ) ≤
          40000 * B * (m:ℝ)^d * allowance M D * R / ((1-ρ)^2 * γ) ∧
        ∀ r : ∀ i, I i, (d:ℝ)*γ ≤ ∑ i, s i (r i) →
          ReadsCoefficients (B := B) hd hm s b A r ∧
          ∀ x : (Fin d → Fin m) → K, (evaluate A r (fun z => C (x z))).natDegree ≤ d*D) := by
  have pos := hg.trans_le hr
  obtain ⟨b⟩ := packets (div_pos hg pos) ((div_le_one pos).mpr hr) hd
  refine ⟨?_,b,?_⟩
  · exact full_count s ρ γ mass
  intro B hb
  constructor
  · intro K inst A N L hl act price
    refine ⟨bill_bound hd s hp hs hg hr mass hl hb b _ _ ?_ ?_,
      reads hd hm s b pos cap A _ act⟩
    · intro i j
      exact (price i).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    · exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) hl)
  · intro K inst A M D rows deg
    refine ⟨bill_bound hd s hp hs hg hr mass (allowance_pos M D) hb b _ _
      (fun i j => allowance_layer m M D j (rows i)) (allowance_coeff M D d),?_⟩
    intro r high
    exact ⟨reads_coefficients hd hm s b pos cap A r high,fun x => tensor_degree A r x deg⟩

end
end ThinMatmul.SharedScan
