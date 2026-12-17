import InitialHeights
import PathHeight
import OrderCyclic
import OrderSupply
import StraightCoordinateMachine
import ThinMatmul.IntegralLayersSupport

namespace ThinMatmul.IntegralAlgebra
open SmoothOrders Population Transpose GroupedRect IntegerGates
variable {m b k : ℕ}

def ScalesWithin (m : ℕ) (c : E m) (cost : ℕ) :=
    let D := (tower m).D
    ∃ N : Network ℤ (Fin (Fourier.rank (orders m))) (Fin (Fourier.rank (orders m))),
      Plain N.gates ∧
      (∀ x : E m, ∀ i, N.eval (fun j => D.coord j x) i = D.coord i (c*x)) ∧ N.cost ≤ cost

/-- Multiplication by one tower element, lowered to integer additions
and subtractions. This counts the input coordinates as well. -/
theorem scale_additions (hm : 0 < m) (size : m ≤ 2^k)
    {c : E m} (small : Height (orders m) c (2^b)) :
    ScalesWithin m c ((2*(b+2*k)+2)*(8*m^2)) := by
  let D := (tower m).D
  let C := BatchBuilder.Cells.mult D c
  have coeff (i j) : (D.coord i (c*D.base j)).natAbs ≤ 2^(b+2*k) := by
    have basis' : Height (orders m) (D.base j) (2^0) := by
      rw [pow_zero]
      exact (basis (orders m) j).height
    exact product_bits hm size small basis' i
  obtain ⟨clean,eq,cost⟩ := IntegerGates.compile C (b+2*k)
    (CoordinateBatchHeight.dense _ _ _ _ _ coeff)
  refine ⟨_,clean,?_,cost.trans (Nat.mul_le_mul_left _ ?_)⟩
  · intro x i
    rw [eq]
    unfold C BatchBuilder.Cells.mult
    erw [Dense.correct,CoordinateBatch.shift]
    rfl
  · refine le_trans ?_ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (rank_bound hm) 2))
    unfold C BatchBuilder.Cells.mult
    erw [Dense.cost,Schedule.size_fin]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (Fourier.rank (orders m))
    rw [Nat.pow_two] at *
    rw [Nat.mul_assoc]
    omega

variable {n C : ℕ} {S : Type} {P : ℕ}

/-- A polynomial bit bound on one coefficient and the common modulus
bound suffice for the claimed exponential cost per scaling. -/
theorem scale_fixed (hm : 0 < m) (size : m ≤ 2^commonBits n)
    {c : E m} (small : Height (orders m) c (2^b)) (poly : b ≤ n^C) :
    ScalesWithin m c (2^(3*commonBits n+C*ell n+6)) := by
  obtain ⟨N,clean,correct,price⟩ := scale_additions hm size small
  refine ⟨N,clean,correct,price.trans ?_⟩
  have bits : b ≤ 2^(C*ell n) := by
    rw [Nat.mul_comm,pow_mul]
    exact poly.trans (Nat.pow_le_pow_left (ell_lower n) C)
  have a := bits.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_left (C*ell n) (commonBits n)))
  have k := (Nat.lt_two_pow_self (n := commonBits n)).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (commonBits n) (C*ell n)))
  have pos := Nat.one_le_two_pow (n := commonBits n+C*ell n)
  have h : 2*(b+2*commonBits n)+2 ≤ 2^(commonBits n+C*ell n+3) := by
    rw [pow_add]
    omega
  refine (Nat.mul_le_mul h (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left size 2))).trans_eq ?_
  rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add,← pow_add]
  congr 1
  omega


open IntegralLayers GradedExpansion Layer WindowPower

/-- The Fourier transform lemma at a fixed scale. Both a row evaluated on a unit input
and an individual stopped path have polynomial coordinate bit lengths.
The same predecessor and allowed-move functions apply before clearing. -/
theorem prefix_scaling (hn : 513 ≤ n) (hc : 4 ≤ C) (hm : 0 < m)
    (size : m ≤ 2^commonBits n) (fs : StepList hm S P)
    (fan : P+1 ≤ 2^(n^C)) (depth : fs.length ≤ n^C)
    (small : ∀ f ∈ cleared fs, EdgeBits m (n^C) f) :
    ∃ z : E m, z ^ m = 1 ∧
    let good := fun c : E m =>
      Height (orders m) c (2^(n^(3*C+1))) ∧
      (∃ v : Fin m → ℤ, (∀ j, (v j).natAbs ≤ 2^(n^(3*C+1))) ∧
        Panel.total (List.finRange m) (fun j => z ^ j.val * (tower m).D.embed (v j)) = c) ∧
      ScalesWithin m c (2^(3*commonBits n+(3*C+1)*ell n+6))
    (∀ j t (s : Tuple S t) (e : Move P),
      allowed (base (cleared fs)) j t s e = allowed (base (raw fs)) j t s e ∧
      previous (base (cleared fs)) j t s e = previous (base (raw fs)) j t s e) ∧
    (∀ j ≤ fs.length, ∀ g : S → E m, (∀ s, Height (orders m) (g s) 1) →
      ∀ s, good (Layer.run ((cleared fs).take j) g s)) ∧
    (∀ j ≤ fs.length, ∀ t ≤ n^C, ∀ (stop : ℕ → Tuple S t → Bool) (s : Tuple S t),
      ∀ a ∈ (plan (base (cleared fs)) t stop).expand j s, good a.coeff) := by
  obtain ⟨z,hz,cyclic⟩ := cyclic_height hm
  refine ⟨z,hz,?_⟩
  intro good
  have pos : 0 < n := by omega
  have h := (Initial.common_bits hn).trans (Nat.pow_le_pow_right pos hc)
  have low : 1 ≤ n^C := Nat.pow_pos pos
  have one := Nat.le_mul_of_pos_left (n^C) low
  have cap : n^C * (n^C * (n^C+2*commonBits n)+2*commonBits n) ≤ n^(3*C+1) := by
    have step := Nat.mul_le_mul_left (n^C) (show n^C+2*commonBits n ≤ 3*n^C by omega)
    have inner : n^C * (n^C+2*commonBits n)+2*commonBits n ≤ n^C*n^C*n := by
      rw [Nat.mul_left_comm] at step
      exact (show _ ≤ n^C*n^C*5 by omega).trans (Nat.mul_le_mul_left _ (by omega))
    exact (Nat.mul_le_mul_left _ inner).trans_eq (by ring)
  have finish {c : E m} {v : ℕ} (x : Height (orders m) c (2^v))
      (y : v ≤ n^(3*C+1)) : good c :=
    ⟨x.weaken (Nat.pow_le_pow_right (by decide) y),
      cyclic c _ (x.weaken (Nat.pow_le_pow_right (by decide) y)),scale_fixed hm size x y⟩
  refine ⟨same_power fs,?_,?_⟩
  · intro j hj g hg s
    refine finish (prefix_bits (i:=0) hm size fan (by simpa using hg) _ small j s) ?_
    rw [zero_add]
    apply le_trans _ cap
    have bound := Nat.mul_le_mul_right (n^C+2*commonBits n)
      ((show 2 ≤ n by omega).trans (Nat.le_self_pow (by omega : C ≠ 0) n))
    exact Nat.mul_le_mul (hj.trans depth) (by omega)
  · intro j hj t ht stop s a ha
    refine finish (path_bits hm size _ small stop j s a ha) ?_
    exact (Nat.mul_le_mul (hj.trans depth)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _)).trans cap

end ThinMatmul.IntegralAlgebra
