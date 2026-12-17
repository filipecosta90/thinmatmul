import ThinMatmul.BinaryBasis
import ThinMatmul.BinaryLaws

/-! Linear maps for the two-block restriction. On the ordinary output
we only require a left inverse for U. Its values on quotient lifts may
be chosen freely since they belong to an off-diagonal block. -/
namespace ThinMatmul.BinarySplit
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.Panel
open ThinMatmul.Interpolate (Local)
open ThinMatmul.BatchRestriction (scale scaleRows scale_shift scale_first scale_combine sumRows)
universe u
variable {K : Type u} [CommRing K] {p : Nat} {I : Type}

theorem back_add (r : Nat) (g h : Rows K p) (e f : Poly K) :
    backwards r p (g+h) (e+f) = backwards r p g e + backwards r p h f := by
  induction p with
  | zero => exact first_add _ _ _
  | succ p ih =>
    have te : tail (g+h) = tail g + tail h := rfl
    simp only [backwards,te,ih,add_at,shift_add]
    rw [add_pair,cons_add]

theorem back_scale (r : Nat) (a : K) (g : Rows K p) (e : Poly K) :
    backwards r p (scaleRows a g) (scale a e) = scaleRows a (backwards r p g e) := by
  induction p with
  | zero => exact scale_first ..
  | succ p ih =>
    have ht : tail (scaleRows a g) = scaleRows a (tail g) := rfl
    rw [backwards,ht,ih,backwards]
    funext i
    cases i using Fin.cases with
    | zero =>
      change scale a (g 0) + shift r (scale a _) = scale a _
      rw [scale_shift]
      exact funext fun _ => (Semiring.left_distrib ..).symm
    | succ i => rfl

theorem pull_add (r : Nat) (x z : Rows K (p+1)) :
    pull r (x+z) = pull r x + pull r z := by
  simp only [pull, combine_add,drop_add,AddCommGroup.neg_add,back_add]

theorem pull_scale (r : Nat) (a : K) (g : Rows K (p+1)) :
    pull r (scaleRows a g) = scaleRows a (pull r g) := by
  have eq (x : Poly K) (j : Nat) : -drop j (scale a x) = scale a (-drop j x) := by
    funext i; simp [drop,scale,Ring.mul_neg]
  rw [pull,scale_combine,eq,back_scale]
  rfl

def readout (r b c : Nat) (j : Fin 4) (y : Local (p+2)) (x : Rows K (p+1)) :=
  if j = 0 then pull r x y.1 y.2 else Q r b c x y.2

theorem readout_add (r b c : Nat) (j : Fin 4) (y : Local (p+2))
    (x z : Rows K (p+1)) :
    readout r b c j y (x+z) = readout r b c j y x + readout r b c j y z := by
  unfold readout
  rw [pull_add,Q_add]
  split <;> rfl

theorem readout_scale (r b c : Nat) (j : Fin 4) (y : Local (p+2))
    (a : K) (x : Rows K (p+1)) :
    readout r b c j y (scaleRows a x) = a * readout r b c j y x := by
  simp only [readout,Q,pull_scale,scale_combine]
  split
  · rfl
  · unfold middle
    split <;> simp [scale,Semiring.mul_zero]

theorem readout_sum (r b c : Nat) (j : Fin 4) (y : Local (p+2))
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

end ThinMatmul.BinarySplit

namespace ThinMatmul.BinarySplit
open Lean.Grind PolynomialSplit BatchRestriction
universe u
variable {K : Type u} [CommRing K] {p : Nat}

theorem lift_scale (r p b c : Nat) (d : K) (z : Poly K) :
    lift r p b c (scale d z) = scaleRows d (lift r p b c z) := by
  have e : scale d (pack b c 0 0 z) = pack b c 0 0 (scale d z) := by
    funext i
    simp only [scale,pack]
    split <;> (try split) <;> simp [Semiring.mul_zero]
  have h : scaleRows d (0 : Rows K p) = 0 := by
    funext i j
    exact Semiring.mul_zero _
  rw [← merge_coords r p (scaleRows d _),scale_combine,scale_coords,lift,lift,
      combine_merge,coords_merge,e,h]

theorem Q_scale (r b c : Nat) (d : K) (g : Rows K (p+1)) :
    Q r b c (scaleRows d g) = scale d (Q r b c g) := by
  rw [Q,scale_combine,Q]
  funext i
  simp only [middle,scale]
  split <;> simp [Semiring.mul_zero]

theorem corrected_add (r b c : Nat) (g h : Rows K (p+1)) :
    corrected r b c (g+h) = corrected r b c g + corrected r b c h := by
  simp only [corrected,Q_add,lift_add,← pull_add]
  congr 1
  funext i j
  simp only [sub_at,add_at]
  grind

theorem corrected_scale (r b c : Nat) (d : K) (g : Rows K (p+1)) :
    corrected r b c (scaleRows d g) = scaleRows d (corrected r b c g) := by
  rw [corrected,Q_scale,lift_scale,corrected,← pull_scale]
  congr 1
  funext i j
  simp only [scaleRows,scale,sub_at]
  grind

end ThinMatmul.BinarySplit
