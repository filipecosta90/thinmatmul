import ThinMatmul.InterpolateSplit

/-!
# Reader bases as linear maps

For a fixed output address, decoding a polynomial row array is a
linear functional over the coefficient field. Evaluate it on unit
rows to obtain the coefficients of the third leg, independently of
the held monomial or the other reader.
-/

namespace ThinMatmul.BatchRestriction
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.Interpolate ThinMatmul.Panel
universe u
variable {K : Type u} [CommRing K] {p : Nat} {I : Type}

def scale (a : K) (x : Poly K) : Poly K := fun i => a * x i
def scaleRows (a : K) (x : Rows K p) : Rows K p := fun i => scale a (x i)

theorem scale_shift (a : K) (x : Poly K) (r : Nat) :
    shift r (scale a x) = scale a (shift r x) := by
  funext i
  simp only [shift,scale]
  split <;> simp [Semiring.mul_zero]

theorem scale_combine (a : K) (x : Rows K (p+1)) (r : Nat) :
    combine r p (scaleRows a x) = scale a (combine r p x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h : tail (scaleRows a x) = scaleRows a (tail x) := rfl
    rw [combine,combine,h,ih,scale_shift]
    funext i
    exact (Semiring.left_distrib ..).symm

theorem scale_first (a : K) (x : Poly K) (n : Nat) :
    PolynomialSplit.first n (scale a x) = scaleRows a (PolynomialSplit.first n x) := by
  funext i j
  cases i using Fin.cases <;> simp [PolynomialSplit.first,scaleRows,scale,Semiring.mul_zero]

theorem scale_coords (a : K) (x : Rows K (p+1)) (r : Nat) :
    coords r p (scaleRows a x) = scaleRows a (coords r p x) := by
  induction p with
  | zero => exact funext fun i => Fin.elim0 i
  | succ p ih =>
    have h : tail (scaleRows a x) = scaleRows a (tail x) := rfl
    have z : -drop r (scaleRows a x 0) = scale a (-drop r (x 0)) := by
      funext i
      simp [scaleRows,scale,drop,Ring.mul_neg]
    have sub (y t : Rows K (p+1)) : scaleRows a y - scaleRows a t = scaleRows a (y-t) := by
      funext i j
      simp [scaleRows,scale]
      grind
    simp only [coords,z,h,scale_first,sub,ih]
    funext i
    cases i using Fin.cases <;> simp [scaleRows]

def readout (r b c : Nat) (j : Fin 4) (y : Local p) (x : Rows K (p+1)) :=
  read j y (PolynomialSplit.decode r b c x)

theorem readout_scale (r b c : Nat) (j : Fin 4) (y : Local p)
    (a : K) (x : Rows K (p+1)) :
    readout r b c j y (scaleRows a x) = a * readout r b c j y x := by
  simp only [readout,PolynomialSplit.decode,scale_coords,scale_combine,Interpolate.read]
  split <;> (try split) <;> (try split) <;>
    simp [scaleRows,scale,left,right,middle,low,drop] <;>
    split <;> simp [Semiring.mul_zero]

theorem readout_add (r b c : Nat) (j : Fin 4) (y : Local p)
    (x z : Rows K (p+1)) :
    readout r b c j y (x+z) = readout r b c j y x + readout r b c j y z := by
  rw [readout,decode_add]
  unfold readout Interpolate.read
  split <;> (try split) <;> (try split) <;> rfl

def sumRows (l : List I) (f : I → Rows K p) : Rows K p :=
  fun j i => total l (fun x => f x j i)

theorem readout_sum (r b c : Nat) (j : Fin 4) (y : Local p)
    (l : List I) (f : I → Rows K (p+1)) :
    readout r b c j y (sumRows l f) = total l (fun i => readout r b c j y (f i)) := by
  induction l with
  | nil =>
    have h := readout_add r b c j y (0 : Rows K (p+1)) 0
    rw [AddCommMonoid.add_zero] at h
    change readout r b c j y (0 : Rows K (p+1)) = 0
    grind
  | cons i l ih =>
    have e : sumRows (i::l) f = f i + sumRows l f := rfl
    rw [e,readout_add,ih,total_cons]

end ThinMatmul.BatchRestriction
