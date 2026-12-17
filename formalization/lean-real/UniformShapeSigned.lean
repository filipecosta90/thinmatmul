import UniformShapePacked
import RamSignedProgram
/-! Integer multiplication with exact recovery from a single word
per entry. The clock also includes the input and output conversions. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open Real Filter WordRAM Straight
open PackedRam (matrix rowOrder times width)
variable {a b c d e f k h C W fee H : ℕ}
variable {P : ParserCharge} {T : Tariff}
variable {A B x u z : ℝ} {Q : MM a b c}

def intRate (C k : ℕ) := rate C k + 96

def Exact (C h d e f k H : ℕ) (Q : MM a b c) (fee W : ℕ) (z : ℝ) :=
  ∀ eq : DecidableEq Q.W,
    let v : Named a b c := ⟨Q,eq⟩
    Tape.read v.tape = some (machine Q) ∧ v.tape.length < W ∧
    (∀ j ∈ v.tape, j < W) ∧ ∃ chip : Chip (2*C), chip.Small h ∧
      let L := v.charge fee fee + v.emit.elapsed chip h 1 1 a b c (k+3) +
        32*(d*e+e*f+d*f)
      L + 1024*(d*f) < W ∧ (L:ℝ) ≤ intRate C k * z ∧
      ∀ (X : Grid d e → ℤ) (Y : Grid e f → ℤ),
        (∀ i, (X i).natAbs ≤ H) → (∀ j, (Y j).natAbs ≤ H) →
        Signed.solve v.emit chip W h H a b c (k+3) d e f (rowOrder X) (rowOrder Y) =
          rowOrder (matrix (times ℤ) X Y)

theorem clock_convert (le : e≤d) (lf : e≤f) (df : ((d*f:ℕ):ℝ)≤z) {L : ℕ}
    (cost : (L:ℝ) ≤ rate C k * z) :
    ((L+32*(d*e+e*f+d*f):ℕ):ℝ) ≤ intRate C k * z := by
  have add : 32*(d*e+e*f+d*f) ≤ 96*(d*f) := by
    have := Nat.mul_le_mul_left d lf
    have := Nat.mul_le_mul_right f le
    omega
  rw [Nat.cast_add,intRate,Nat.cast_add,add_mul]
  refine add_le_add cost ((Nat.cast_le.mpr add).trans ?_)
  rw [Nat.cast_mul (96:ℕ)]
  exact mul_le_mul_of_nonneg_left df (by positivity)

theorem centered (le : e≤d) (lf : e≤f) (df : ((d*f:ℕ):ℝ)≤z)
    (clock : Ran C h d e f k (Monic.data (Signed.legal h e H)) Q fee W z)
    (limit : ((intRate C k:ℝ)+1024)*z < W) :
    Exact C h d e f k H Q fee W z := by
  intro eq
  let v : Named a b c := ⟨Q,eq⟩
  obtain ⟨read,len,small,chip,fast,_,cost,out⟩ := clock eq
  have one : (Monic.data (Signed.legal h e H)).length = 1 := rfl
  rw [one] at cost out
  have price := clock_convert le lf df cost
  refine ⟨read,len,small,chip,fast,addresses price df limit,price,?_⟩
  intro X Y hx hy
  let m := Signed.modulus h e H
  have result := out (Signed.coeff (Signed.legal h e H))
    (fun i => (X i : ZMod m)) (fun i => (Y i : ZMod m))
  rw [Signed.encode_data,Signed.encode_data] at result
  have law : (Signed.coeff (Signed.legal h e H)).op = Signed.timesMod m := rfl
  rw [law,Signed.residue,Signed.encode_data,Signed.data_bits] at result
  exact (congrArg (List.map (Signed.decodeInt m)) result).trans (Signed.restore h X Y hx hy)

def Integer (P : ParserCharge) (T : Tariff) (C h W : ℕ) (A B x u : ℝ) (e H : ℕ) : Prop :=
  let k := power P T
  let t := k+3
  let a := side (A*(x/t))
  let b := side ((logb 2 e / x)*(x/t))
  let c := side (B*(x/t))
  Exact C h (side (A*x)) e (side (B*x)) k H (Mesh.build a b c).P
    (Mesh.charge P T a b c) W ((2:ℝ)^(u*x))

theorem signed (bill : Paid P T A (logb 2 e/x) B x u)
    (hx : 0<x) (he : 0<e) (hh : 0<h) (budget : 2^(16*h) ≤ side (A*x)*side (B*x))
    (small : e ≤ 2^(C*h)) (size : H ≤ 2^(C*h)) (le : e≤side (A*x)) (lf : e≤side (B*x))
    (room : capacity h (3*C+2) ≤ W)
    (limit : ((intRate (3*C+2) (power P T):ℝ)+1024)*2^(u*x) < W) :
    Integer P T (3*C+2) h W A B x u e H := by
  have fit := (Signed.data_bits h e H).le.trans (Signed.bits_fit hh small size)
  have hs : 0 < lengthBits 0 (Monic.data (Signed.legal h e H)) := by
    rw [Signed.data_bits];unfold PackedRam.width;omega
  have cost : ((rate (3*C+2) (power P T):ℝ)+1024)*2^(u*x) < W := by
    refine lt_of_le_of_lt ?_ limit
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr
      (Nat.le_add_right ..)) _) (by positivity)
  have packed₀ := packed bill hx he hh budget hs fit (Monic.data_valid _) room cost
  have ht : 0 < power P T+3 := by omega
  obtain ⟨df,_⟩ := Field.volume (side_pos _) (side_pos _) (side_pos _) ht bill.1
    (scale_le ht A _) (scale_le ht B _) bill.2.1
  exact centered le lf df packed₀ limit

end ThinMatmul.Aspect.Mesh.Transition
