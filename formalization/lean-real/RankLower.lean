import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# One output column forces one product per left input entry

Test the expansion on the coordinate vectors of a single output
column. From the values of the first forms alone, a linear decoder
then recovers every entry of the left matrix. The proof also works
for separated functions without a linearity assumption.
-/
namespace ThinMatmul
universe u u₁ u₂ u₃ u₄
variable {K : Type u} [Field K] {I : Type u₁} {J : Type u₂} {H : Type u₃} {R : Type u₄}
  [Fintype I] [Fintype J] [Fintype R]

/-- Only the entries in column h of the expansion are needed. -/
theorem rank_lower_column (h : H)
    (f : R → Matrix I J K → K) (g : R → Matrix J H K → K) (W : R → Matrix I H K)
    (expand : ∀ X Y i, (X * Y) i h = ∑ r, (f r X * g r Y) * W r i h) :
    Fintype.card I * Fintype.card J ≤ Fintype.card R := by
  classical
  let test (j : J) : Matrix J H K := Matrix.of fun k l => if k = j ∧ l = h then 1 else 0
  have recover (X : Matrix I J K) (i : I) (j : J) : (X * test j) i h = X i j := by
    simp [Matrix.mul_apply,test]
  let decode : (R → K) →ₗ[K] (I × J → K) :=
    { toFun := fun t ij => ∑ r, (t r * g r (test ij.2)) * W r ij.1 h
      map_add' := by
        intro x y
        funext ij
        simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext ij
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc] }
  have onto : Function.Surjective decode := by
    intro x
    let X : Matrix I J K := Matrix.of fun i j => x (i,j)
    refine ⟨fun r => f r X, ?_⟩
    funext ij
    exact (expand X (test ij.2) ij.1).symm.trans (recover X ij.1 ij.2)
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod] using
    LinearMap.finrank_le_finrank_of_surjective onto

/-- The bound is independent of the positive number of output columns. -/
theorem rank_lower [Nonempty H]
    (f : R → Matrix I J K → K) (g : R → Matrix J H K → K) (W : R → Matrix I H K)
    (expand : ∀ X Y, X * Y = ∑ r, (f r X * g r Y) • W r) :
    Fintype.card I * Fintype.card J ≤ Fintype.card R := by
  obtain ⟨h⟩ := ‹Nonempty H›
  apply rank_lower_column h f g W
  intro X Y i
  rw [expand,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul]

theorem square_rank_lower {N m r : ℕ} (hm : 0 < m)
    (f : Fin r → Matrix (Fin N) (Fin N) K → K)
    (g : Fin r → Matrix (Fin N) (Fin m) K → K)
    (W : Fin r → Matrix (Fin N) (Fin m) K)
    (expand : ∀ X Y, X * Y = ∑ t, (f t X * g t Y) • W t) :
    N^2 ≤ r := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  simpa only [Fintype.card_fin,sq] using rank_lower f g W expand

end ThinMatmul
