import RamProduction
import RamMeasured

/-! Signed inputs use the same numeric assembler as finite rings.
Computing the centered dyadic modulus and choosing all dimensions
uses only the supplied magnitude bound and integer shape data. -/
namespace ThinMatmul.WordRAM
open PackedRam (width lanes blocks rowOrder matrix times)
open Straight (Grid)
namespace Signed
variable {W t d e f C D h H Z J : ℕ} {s : Designer}

def integer (src : Designer) (W h C D H t d e f : ℕ) (X Y : List ℤ) :=
  let m := modulus h e H
  (executeBy src (Monic.data_valid (legal h e H)) W h C D t d e f [1]
    (X.map (encodeInt m)) (Y.map (encodeInt m))).map (decodeInt m)

def IntegerRun (s : Designer) (W h C D H t d e f Z k : ℕ) : Prop :=
  (∃ u, build s (Monic.data_valid (legal h e H)) W h C D t d e f = some u ∧
      u.body.Fits u.a u.b u.c ∧ u.hardware.chip.Small h ∧
      ∀ z ≤ Z*(u.a*u.c)^t, z + u.time h t 1 (width (modulus h e H)) d e f +
        32*(d*e + e*f + d*f) ≤ k) ∧
    ∀ (x : Grid d e → ℤ) (y : Grid e f → ℤ),
      (∀ i, (x i).natAbs ≤ H) → (∀ j, (y j).natAbs ≤ H) →
      integer s W h C D H t d e f (rowOrder x) (rowOrder y) =
        rowOrder (matrix (times ℤ) x y)

theorem data_bits (h e H : ℕ) :
    lengthBits 0 (Monic.data (legal h e H)) = width (modulus h e H) := by
  rw [Monic.data,len_cons,len_nil,add_zero,Digit.span,add_zero]

theorem to_integer (hh : 0 < h) (rows : e ≤ d) (cols : e ≤ f)
    (fit : width (modulus h e H) ≤ C*h)
    (made : Produced s (Monic.data_valid (legal h e H)) W h C D t d e f Z
      (J*blocks (d*f*width (modulus h e H)) h)) :
    IntegerRun s W h C D H t d e f Z ((J*C+96)*(d*f)) := by
  obtain ⟨⟨u,hit,shape,fast,cost⟩,res⟩ := made
  rw [data_bits] at cost
  refine ⟨⟨u,hit,shape,fast,?_⟩,?_⟩
  · intro z hz
    have small := (cost z hz).trans (block_price hh fit J d f)
    have := Nat.mul_le_mul_right f rows
    have := Nat.mul_le_mul_left d cols
    rw [add_mul]
    exact Nat.add_le_add small (by omega)
  intro x y hx hy
  let m := modulus h e H
  have eq := res (coeff (legal h e H)) (fun i => (x i : ZMod m)) (fun i => (y i : ZMod m))
  dsimp only at eq
  rw [one_lane,encode_data,encode_data] at eq
  have law : (coeff (legal h e H)).op = timesMod m := rfl
  rw [law,residue,encode_data] at eq
  exact (congrArg (List.map (decodeInt m)) eq).trans (restore h x y hx hy)

end Signed
end ThinMatmul.WordRAM
