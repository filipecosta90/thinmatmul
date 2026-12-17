import ThinMatmul.PackedRamBits

/-!
# Coordinates of finite rings and polynomial-basis fields

The input presentation lists its residue digits in memory order.
For a field all moduli equal p. The proof also allows unequal
moduli, without assumptions on how the generators multiply.
-/
namespace ThinMatmul.PackedRam
open Lean.Grind IntModule AddCommMonoid
universe u
variable {U : Type u} [IntModule U] {p : Nat}

def width (p : Nat) := (p-1).log2 + 1

theorem width_bounds (hp : 2 ≤ p) : p ≤ 2^width p ∧ 2^width p ≤ p*p := by
  have lo := Nat.log2_self_le (show p-1 ≠ 0 by omega)
  have hi := Nat.lt_log2_self (n:=p-1)
  unfold width
  refine ⟨by omega,?_⟩
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul (by omega) hp

def digitWeight (a : U) (j : Nat) := ((2^j:Nat):Int) • a

theorem digit_read (a : U) (x s : Nat) :
    sum s (fun i => if x.testBit i then digitWeight a i else 0) =
      ((x % (2^s):Nat):Int) • a := by
  induction s with
  | zero => simp [sum,zero_zsmul]
  | succ s ih =>
    rw [sum,ih,Nat.mod_pow_succ,Int.natCast_add,add_zsmul,
      Nat.testBit_eq_decide_div_mod_eq]
    have h := Nat.mod_lt (x/2^s) (by decide : 0 < 2)
    rcases (show x/2^s%2 = 0 ∨ x/2^s%2 = 1 by omega) with h|h <;>
      simp [h,digitWeight,zero_zsmul]

structure Coordinate (U : Type u) where
  modulus : Nat
  large : 2 ≤ modulus
  digit : U → Fin modulus
  generator : U

namespace Coordinate
def bits : List (Coordinate U) → Nat
  | [] => 0
  | d :: l => width d.modulus + bits l

def size : List (Coordinate U) → Nat
  | [] => 1
  | d :: l => d.modulus * size l

omit [IntModule U] in
theorem size_bits (l : List (Coordinate U)) : size l ≤ 2^bits l ∧ 2^bits l ≤ size l * size l := by
  induction l with
  | nil => simp [bits,size]
  | cons d l ih =>
    rw [bits,size,Nat.pow_add]
    obtain ⟨lo,hi⟩ := width_bounds d.large
    refine ⟨Nat.mul_le_mul lo ih.1,?_⟩
    rw [show d.modulus * size l * (d.modulus * size l) =
        d.modulus * d.modulus * (size l * size l) by ac_rfl]
    exact Nat.mul_le_mul hi ih.2

omit [IntModule U] in
theorem field_bits (l : List (Coordinate U)) (h : ∀ d ∈ l, d.modulus = p) :
    size l = p^l.length ∧ bits l = l.length * width p := by
  induction l with
  | nil => simp [size,bits]
  | cons d l ih =>
    obtain ⟨a,b⟩ := ih (fun c hc => h c (by simp [hc]))
    rw [size,bits,List.length_cons,h d (by simp),a,b,Nat.pow_succ,Nat.succ_mul,Nat.mul_comm p,Nat.add_comm (width p)]
    trivial

def write (x : U) : (l : List (Coordinate U)) → Word (bits l)
  | [] => ⟨0,Nat.two_pow_pos _⟩
  | d :: l =>
    let z : Word (width d.modulus) := ⟨(d.digit x).val,
      Nat.lt_of_lt_of_le (d.digit x).isLt (width_bounds d.large).1⟩
    join z (write x l)

def weight : List (Coordinate U) → Nat → U
  | [], _ => 0
  | d :: l, j =>
    if j < width d.modulus then digitWeight d.generator j else weight l (j-width d.modulus)

def read (x : U) (l : List (Coordinate U)) :=
  (l.map (fun d => ((d.digit x).val:Int) • d.generator)).sum

theorem decode (x : U) (l : List (Coordinate U)) :
    sum (bits l) (fun i => if (write x l).val.testBit i then weight l i else 0) = read x l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    change sum (width d.modulus + bits l) _ = _
    rw [sum_length]
    simp only [write,join_bit,weight,read,List.map_cons,List.sum_cons]
    congr 1
    · have h : (d.digit x).val < 2^width d.modulus :=
        Nat.lt_of_lt_of_le (d.digit x).isLt (width_bounds d.large).1
      rw [← Nat.mod_eq_of_lt h]
      rw [← digit_read]
      apply sum_congr
      intro i hi
      simp [hi,Nat.mod_eq_of_lt h]
    · refine Eq.trans ?_ ih
      apply sum_congr
      intro i hi
      simp [show ¬ width d.modulus + i < width d.modulus by omega]

def encoding (l : List (Coordinate U)) (h : ∀ x, read x l = x) : Encoding U (bits l) where
  encode x := write x l
  weight := weight l
  read x := (decode x l).trans (h x)
end Coordinate

end ThinMatmul.PackedRam
