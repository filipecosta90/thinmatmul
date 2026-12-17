import SectionThreePower
import SectionThreeDegree

/-! Construct the common triangular data and the complete powered
multiplication formula from a degree-bounded seed of Lemma 3.1. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Polynomial Border
variable {K : Type} [Field K] {b k d R D : ℕ}

theorem seed_power (seed : SeedTerms K b k R D) :
    Nonempty (Powered K b k R (basisBound R (b^2) D)) := by
  obtain ⟨x,y,z,h,hh,dx,dy,dz,ok⟩ := seed
  let e := squareIndex b
  let f := columnIndex b k
  let A (t : Fin R) (i : Fin (b^2)) := x (e.symm i) t
  obtain ⟨B,a,Q,lead,agree,cap,_,first,factors⟩ := bounded_bases A hh (fun i j => dx _ i)
  have small : D ≤ basisBound R (b^2) D := by
    simp only [basisBound,width]
    omega
  refine ⟨⟨fun i j => Q * B i j,fun i j => y (f.symm j) i,
    fun i j => z (f.symm i) j,a+h,cap,first,fun i j => (dy _ _).trans small,
    fun i j => (dz _ _).trans small,factors,?_⟩⟩
  intro d x' y' i l
  have result := flat lead agree (fun j => y (f.symm j)) (fun j => z (f.symm j))
    (t := indicator K e f)
    (fun i j w => ok (e.symm i) (f.symm j) (f.symm w))
    x' y' (fun t => f (i t,l t))
  rw [product_identity] at result
  exact result

end ThinMatmul.SectionThree
