import IntegerChoiceCurved
import CurveGrant

/-! Compute the exact per-axis principal directly from integer weights.
The only rounding is a single nonnegative integer quotient. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerChoice
open MultiState (Leg)
open Shape (rotate)
open SingleRun (loan)
open Aspect.Splits (axes)
variable {D a b c : ℕ} {w : Leg → ℕ} {z : Leg → ℝ}

def gainNumerator (w : Leg → ℕ) (i : Leg) := 4*w (rotate i)*w (rotate (rotate i))

def account (n d s D : ℕ) (w : Leg → ℕ) (i : Leg) :=
  100*d + (gainNumerator w i*s*loan 300000 n + D^2 - 1)/D^2

theorem ceil_eq (x y : ℕ) (h : 0 < y) : (x+y-1)/y = ⌈(x:ℝ)/y⌉₊ := by
  have e (k : ℕ) : (x+y-1)/y ≤ k ↔ ⌈(x:ℝ)/y⌉₊ ≤ k := by
    rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul h,Nat.succ_mul,
      Nat.ceil_le,div_le_iff₀ (by positivity)]
    rw [show (x:ℝ) ≤ k*(y:ℝ) ↔ x ≤ k*y by exact_mod_cast Iff.rfl]
    omega
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

theorem scaled (law : Law axes D w z) (i : Leg) :
    Aspect.Splits.rate z i * D^2 = gainNumerator w i := by
  unfold Aspect.Splits.rate gainNumerator
  push_cast
  rw [← law.number,← law.number]
  ring

theorem exact (law : Law axes D w z) (n d s : ℕ) (i : Leg) :
    account n d s D w i = Aspect.Splits.cap n d s (Aspect.Splits.rate z i) := by
  have p := law.positive
  rw [account,Aspect.Splits.cap,ceil_eq _ _ (by positivity)]
  push_cast
  rw [← scaled law]
  congr 2
  field_simp

theorem principal (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n d s : ℕ) (i : Leg) :
    Aspect.Splits.principal n d s (Shape.z a b c) (Aspect.Splits.idx i) =
      2^(account n d s (areaSum a b c) (opposite a b c) i) := by
  rw [Aspect.Splits.principal,Aspect.Splits.axis_idx,exact (shape ha hb hc)]

theorem account_size (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n d s : ℕ) (i : Leg) :
    account n d s (areaSum a b c) (opposite a b c) i ≤ 100*d+s*loan 300000 n := by
  rw [exact (shape ha hb hc),Aspect.Splits.cap]
  apply Nat.add_le_add_left
  rw [Nat.ceil_le,Nat.cast_mul]
  have e := (Shape.gain_lt_one (by positivity : (0:ℝ)<a) (by positivity : (0:ℝ)<b)
    (by positivity : (0:ℝ)<c) i).le
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) e

end ThinMatmul.IntegerChoice
