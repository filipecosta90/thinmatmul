import GradeMeterRoots
import SeedCut

/-! A branch grade is a sum of centered split indicators. Work over
integer pairs, retaining the product of the class sizes as denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open BlockVariance

structure Split where
  offset : ℕ
  second : Bool
  side : Bool

def describe : (l : List Move) → Tuple l → List Split
  | [], _ => []
  | m::l, x => ⟨m.offset,m.second,x.1.fst⟩ :: describe l x.2

namespace Split
def mass (m : Split) := ReaderSwap.mass m.second (m.offset+1)
def width (m : Split) := ReaderSwap.width m.second m.second (m.offset+1)
def score (m : Split) : ℤ :=
  (if m.second = m.side then (m.mass:ℤ) else 0) - (m.width:ℤ)

theorem dimensions (m : Split) : 2 ≤ m.mass ∧ m.width ≤ m.mass ∧ m.offset+1 ≤ m.mass := by
  have pos : 0 < m.offset+1 := by omega
  have a : 0 < ReaderSwap.a0 m.second (m.offset+1) :=
    ReaderSwap.width_pos (branch:=false) pos
  have b : 0 < ReaderSwap.a1 m.second (m.offset+1) :=
    ReaderSwap.width_pos (branch:=true) pos
  have e : ReaderSwap.a0 m.second (m.offset+1) + ReaderSwap.a1 m.second (m.offset+1) =
      m.mass := ReaderSwap.sizes _ _
  have f : m.offset+1 ≤ ReaderSwap.a0 m.second (m.offset+1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold width ReaderSwap.width
  split <;> omega

theorem small (m : Split) : m.score.natAbs ≤ m.mass := by
  have e := m.dimensions.2.1
  unfold score
  split <;> omega

def extend (m : Split) (q : Fraction) : Fraction :=
  ⟨q.top * m.mass + m.score * q.den, m.mass*q.den⟩

theorem extend_eq (m : Move) (x : m.Slot) (q : Fraction) (pos : 0 < q.den) :
    ((Split.mk m.offset m.second x.fst).extend q).read = q.read + m.centered ℚ x := by
  have h : 0 < ReaderSwap.mass m.second m.n := ReaderSwap.mass_pos (Nat.succ_pos _)
  simp only [extend,Fraction.read,score,width,mass,Move.centered,Move.digit,ReaderSwap.bit,
    ReaderSwap.grade,Move.n,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul]
  unfold Move.n at h
  split <;> push_cast <;> field_simp
  ring
end Split

def fractionSum : List Split → Fraction
  | [] => zero
  | m::l => m.extend (fractionSum l)

theorem positive (l : List Split) : 0 < (fractionSum l).den := by
  induction l with
  | nil => exact Nat.one_pos
  | cons m l ih => exact Nat.mul_pos (by have := m.dimensions;omega : 0 < m.mass) ih

theorem describe_eq (l : List Move) (x : Tuple l) :
    (fractionSum (describe l x)).read = BlockVariance.center ℚ l x := by
  induction l with
  | nil => exact zero_value
  | cons m l ih =>
    rw [describe,fractionSum,Split.extend_eq _ _ _ (positive _),ih,BlockVariance.center]

theorem describe_size (l : List Move) (x : Tuple l) :
    (fractionSum (describe l x)).den = (tuples l).size := by
  rw [tuples_size]
  induction l with
  | nil => rfl
  | cons m l ih =>
    change ReaderSwap.mass m.second m.n * (fractionSum (describe l x.2)).den = _
    rw [ih,List.map_cons,List.prod_cons]

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
