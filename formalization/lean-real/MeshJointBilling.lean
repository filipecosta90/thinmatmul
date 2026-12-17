import MeshJointTable
import MeshJointBound

/-! Uniform size of every integer in the Euclidean pass. The bill
uses the sum of the actual clearing exponents, layer traversals and
recursive Euclidean calls. Coefficients are generated in table order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh.JointTable
open SmoothOrders IntegralPlain Scale ShortListScale
open BudgetTransfer.Flat (combineBits jointBits)
open Cascade.Compile (Poly)
variable {n d C N : ℕ}

def bits (n d : ℕ) := commonBits n * expense d + 1

theorem sizes (m p : choices n → ℕ) (ok : ∀ i, 0<m i ∧ m i ≤ dim n)
    (small : ∀ i, p i ≤ expense d) :
    ∀ i, 0 < m i ^ p i ∧ m i ^ p i < 2^(bits n d) := by
  intro i
  refine ⟨Nat.pow_pos (ok i).1,?_⟩
  apply (Nat.pow_le_pow_left (ok i).2 (p i)).trans_lt
  rw [dim,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (small i)))

def fees (l : List Cell) (width : ℕ) := (run l).2 * width^2

def envelope (N : ℕ) :=
  let k := N*N+1
  let w := k + ((k+1)*(2*k)+1)*N + N + 2
  (N*(3*N) + N*N + 4*(N*(2*k)) + (2*N^2 + 10*N)) * w^2

theorem envelope_poly : Poly envelope := by
  have x := Poly.linear
  have k := (x.mul x).add (Poly.constant 1)
  have w := (((k.add ((((k.add (Poly.constant 1)).mul ((Poly.constant 2).mul k)).add
    (Poly.constant 1)).mul x)).add x).add (Poly.constant 2))
  have q := (Poly.constant 4).mul (x.mul ((Poly.constant 2).mul k))
  have e := ((Poly.constant 2).mul (x.power 2)).add ((Poly.constant 10).mul x)
  exact ((((x.mul ((Poly.constant 3).mul x)).add (x.mul x)).add q).add e).mul (w.power 2)

theorem limit (m p l : choices n → ℕ) (ok : ∀ i, 0<m i ∧ m i ≤ dim n)
    (small : ∀ i, p i ≤ expense d) (layers : ∀ i, l i ≤ 3*N)
    (few : (choices n).card ≤ N) (base : commonBits n ≤ N) (exp : expense d ≤ N) :
    fees (table m p l) (combineBits n (bits n d)) ≤ envelope N := by
  have k : bits n d ≤ N*N + 1 := Nat.succ_le_succ (Nat.mul_le_mul base exp)
  have e : (∑ i, p i) ≤ N*N := by
    have z := Finset.sum_le_card_nsmul Finset.univ p N (fun i _ => (small i).trans exp)
    exact (show ∑ i, p i ≤ (choices n).card * N by simpa using z).trans (Nat.mul_le_mul_right _ few)
  have t : (∑ i, l i) ≤ N*(3*N) := by
    have z := Finset.sum_le_card_nsmul Finset.univ l (3*N) (fun i _ => layers i)
    exact (show ∑ i, l i ≤ (choices n).card * (3*N) by simpa using z).trans
      (Nat.mul_le_mul_right _ few)
  have step := Select.joint_cost (fun i => m i ^ p i) (indices n)
    (fun i => (sizes m p ok small i).2)
  rw [show (indices n).length = (choices n).card by simp [indices]] at step
  have euclid := step.trans (Nat.mul_le_mul few (Nat.mul_le_mul_left 2 k))
  rw [fees,exact]
  unfold envelope cost combineBits jointBits
  dsimp only
  gcongr

end ThinMatmul.Aspect.Mesh.JointTable
