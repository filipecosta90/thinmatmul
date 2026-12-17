import ThinMatmul.FourierAlgebra

/-! Orthogonality and inversion of the product-root transform. -/

namespace ThinMatmul.Fourier
open Lean.Grind ThinMatmul.Panel
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {m n : Nat} {ζ η : K}

theorem geom_product (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n)
    (hz : ζ ^ m = 1) (he : η ^ n = 1) :
    geom (ζ * η) (m*n) = geom ζ m * geom η n := by
  let g := fun i : Fin m × Fin n => ζ ^ i.1.val * η ^ i.2.val
  unfold geom
  rw [← total_fin,← total_fin,← total_fin]
  refine Eq.trans ?_ ((residues_sum hm hn co g).trans ?_)
  · apply total_congr
    intro i _
    rw [CommSemiring.mul_pow,periodic hz,periodic he]
    rfl
  · rw [through_total _ _ (fun v => v * total (List.finRange n) (fun j => η ^ j.val))
      (fun x y => Semiring.right_distrib x y _)]
    apply total_congr
    intro i _
    exact (through_total _ _ (fun u => ζ ^ i.val * u) (Semiring.left_distrib _)).symm

theorem Principal.prod (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n)
    (hz : ζ ^ m = 1) (he : η ^ n = 1) (az : Principal m ζ) (ae : Principal n η) :
    Principal (m*n) (ζ*η) := by
  intro k
  have z : (ζ ^ k) ^ m = 1 := by rw [pow_swap,hz,Semiring.one_pow]
  have e : (η ^ k) ^ n = 1 := by rw [pow_swap,he,Semiring.one_pow]
  have d : m*n ∣ k ↔ m ∣ k ∧ n ∣ k :=
    ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right ..) h,
      Nat.dvd_trans (Nat.dvd_mul_left ..) h⟩,
     fun h => co.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [CommSemiring.mul_pow,geom_product hm hn co z e,az k,ae k,Semiring.natCast_mul]
  simp only [d]
  grind

theorem product_principal (l : List (Digit K)) (ok : compatible l) :
    Principal (modulus l) (root l) := by
  induction l with
  | nil =>
    intro k
    simp [modulus,geom_one,Semiring.natCast_one]
  | cons d l ih =>
    exact Principal.prod d.pos (modulus_pos _) ok.1 d.order (root_order _)
      d.principal (ih ok.2)

end ThinMatmul.Fourier
