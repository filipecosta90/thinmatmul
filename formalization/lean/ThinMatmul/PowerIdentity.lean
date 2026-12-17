import ThinMatmul.PowerNetwork
import ThinMatmul.PoweredPorts
import ThinMatmul.FourierAlgebra

/-! Coefficient identity for the tensor of the three sparse maps.
The product coordinates are actual indices of the enlarged matrix. -/
namespace ThinMatmul.PowerDigits
open Lean.Grind StoppedList WindowPower Layer ScanCircuit GroupedCopies
universe u
variable {K : Type u} [CommRing K] {J S : Type} {I x y k r P : Nat}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (key : J → Option (Input I x y))
  (slot : Fin r → S) (Y : Fin r → Input I y k → K) (Z : Input I x k → Fin r → K)

def single (i : Input I x y) (j : Input I y k) (o : Input I x k) :=
  sumOn (wire r).base.entries fun w =>
    run fs (start a key i) (slot w) * Y w j * Z o w

def many (t : Nat) (i : Input (I^t) (x^t) (y^t))
    (j : Input (I^t) (y^t) (k^t)) (o : Input (I^t) (x^t) (k^t)) :=
  sumOn ((wire r).items t).entries fun w =>
    power (run fs) t (liftStart a key t i) (slots slot t w) *
      tensor (wire r) (block I y k) Y t w j *
      tensor (block I x k) (wire r) Z t o w

private theorem rearrange (a b c d e f : K) :
    a*d*(b*e)*(c*f) = a*b*c*(d*e*f) := by grind

theorem many_join (t : Nat) (i : Input I x y) (i' : Input (I^t) (x^t) (y^t))
    (j : Input I y k) (j' : Input (I^t) (y^t) (k^t))
    (o : Input I x k) (o' : Input (I^t) (x^t) (k^t)) :
    many a fs key slot Y Z (t+1) ((block I x y).join t i i')
      ((block I y k).join t j j') ((block I x k).join t o o') =
      single a fs key slot Y Z i j o * many a fs key slot Y Z t i' j' o' := by
  rw [many,Axis.sum_join,single,Copies.mul_out,many]
  apply congrArg (sumOn _)
  funext w
  rw [← sumOn_mul]
  apply congrArg (sumOn _)
  funext w'
  simp only [left_join,tensor,Axis.proj]
  exact rearrange .. 

theorem many_zero (i : Input (I^0) (x^0) (y^0))
    (j : Input (I^0) (y^0) (k^0)) (o : Input (I^0) (x^0) (k^0)) :
    many a fs key slot Y Z 0 i j o = 1 := by
  simp only [many,Axis.unit_list,sumOn_cons,left_zero,tensor,sumOn_nil,
    Semiring.one_mul,Semiring.add_zero]


theorem identity (embed : Int → K) (one : embed 1 = 1)
    (mul : ∀ a b, embed (a*b) = embed a * embed b)
    (c : Int) (base : ∀ i j o, single a fs key slot Y Z i j o =
      embed (c * (Target I x y k).coeff i j o)) (t : Nat)
    (i : Input (I^t) (x^t) (y^t))
    (j : Input (I^t) (y^t) (k^t)) (o : Input (I^t) (x^t) (k^t)) :
    many a fs key slot Y Z t i j o =
      embed (c^t * (Target (I^t) (x^t) (y^t) (k^t)).coeff i j o) := by
  induction t with
  | zero =>
    rw [many_zero,target_zero (I:=I) (x:=x) (y:=y) (k:=k),Int.pow_zero,Int.mul_one,one]
  | succ t ih =>
    rw [← (block I x y).back t i,← (block I y k).back t j,← (block I x k).back t o,
      many_join,target_join,base,ih,← mul]
    apply congrArg embed
    rw [Int.pow_succ]
    grind

end ThinMatmul.PowerDigits
