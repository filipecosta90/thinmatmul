import GradeCenter

/-! Price all products and differences, before any cancellation.
The schedule size bounds every partial denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open BlockVariance

open Cascade.Compile (Poly)

theorem sum_height (l : List Split) :
    (fractionSum l).top.natAbs ≤ l.length * (fractionSum l).den := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons m l ih =>
    simp only [fractionSum,Split.extend,List.length_cons]
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ ih)
      (Nat.mul_le_mul_right _ m.small)).trans (le_of_eq (by ring))

theorem sum_length (l : List Split) : l.length + 1 ≤ (fractionSum l).den := by
  induction l with
  | nil => exact le_rfl
  | cons m l ih =>
    have v := Nat.mul_le_mul m.dimensions.1 ih
    change l.length+1+1 ≤ m.mass*(fractionSum l).den
    omega

def centerRun : List Split → Bill Fraction
  | [] => ⟨zero,1⟩
  | m::l =>
    let q := centerRun l
    let a := m.mass + m.offset + m.width
    let b := q.out.top.natAbs + q.out.den
    ⟨m.extend q.out, q.fee + 32 * word a b⟩

theorem centerRun_eq (l : List Split) : (centerRun l).out = fractionSum l := by
  induction l with
  | nil => rfl
  | cons m l ih => exact congrArg m.extend ih

def stepFee (A : ℕ) := 32 * (A+A+A+(A*A+A)+8)^2

theorem centerRun_cost {A : ℕ} (l : List Split) (small : (fractionSum l).den ≤ A) :
    (centerRun l).fee ≤ 1 + l.length * stepFee A := by
  induction l with
  | nil => exact Nat.le_add_right 1 _
  | cons m l ih =>
    change m.mass*(fractionSum l).den ≤ A at small
    have a := (Nat.le_mul_of_pos_right _ (positive l)).trans small
    have b := (Nat.le_mul_of_pos_left _ (show 0 < m.mass by have := m.dimensions;omega)).trans small
    have c := (sum_height l).trans (Nat.mul_le_mul ((Nat.le_of_succ_le (sum_length l)).trans b) b)
    have d := m.dimensions
    simp only [centerRun,centerRun_eq,List.length_cons]
    rw [Nat.succ_mul l.length,← Nat.add_assoc]
    apply Nat.add_le_add (ih b)
    refine Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left ?_ 2)
    exact Nat.add_le_add_right (Nat.add_le_add
      ((Nat.log2_le_self _).trans (by omega)) ((Nat.log2_le_self _).trans (by omega))) _

def centerCost (A : ℕ) := 1 + A * stepFee A

theorem center_poly {f : ℕ → ℕ} (a : Poly f) : Poly (fun N => centerCost (f N)) :=
  (Poly.constant 1).add (a.mul ((Poly.constant 32).mul
    (((((a.add a).add a).add ((a.mul a).add a)).add (Poly.constant 8)).power 2)))

theorem points (A : ℕ) {X J : Type} {ms : List Move} (e : (Tuple ms × J) ≃ X) (x : X)
    (fit : (tuples ms).size ≤ A) :
    let y := centerRun (describe ms (e.symm x).1)
    y.out.read = LiveChart.points e x ∧ y.fee ≤ centerCost A := by
  let l := describe ms (e.symm x).1
  have s : (fractionSum l).den ≤ A := (describe_size ..).le.trans fit
  exact ⟨(congrArg Fraction.read (centerRun_eq _)).trans (describe_eq ..),
    (centerRun_cost l s).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.le_of_succ_le (sum_length l)).trans s)) _)⟩

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
