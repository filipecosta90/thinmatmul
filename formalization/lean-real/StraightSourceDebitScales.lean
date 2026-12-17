import StraightSourceDebitRow

/-! Compile every scale gate of each algebra source network into the
coefficient matrix actually used by the coordinate projection. Use
the largest coordinate bit length of that scale to bound all dot products.
Each multiplication and addition is charged the square of the bit width. -/
set_option autoImplicit false
set_option maxHeartbeats 270000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra IntegralPlain AlgebraDots Transpose SmoothOrders ShortListScale
open CoordinateBatchHeight (Small)
variable {m n q d C t L N D u v a b : ℕ} {ρ : ℝ} {R : Type}

namespace Scales
local notation "r" => Fourier.rank (orders m)

def bits (c : E m) :=
  (Finset.univ.sup fun i => ((tower m).D.coord i c).natAbs.log2) + 1

theorem bits_ok (c : E m) : narrow (coordinates (tower m).D c) (bits c) := by
  intro i
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.succ_le_succ (Finset.le_sup (f:=fun i => ((tower m).D.coord i c).natAbs.log2) (Finset.mem_univ i))))

theorem bits_le (c : E m) (h : ∀ i, ((tower m).D.coord i c).natAbs ≤ 2^b) : bits c ≤ b+1 := by
  apply Nat.succ_le_succ
  apply Finset.sup_le
  intro i _
  by_cases e : ((tower m).D.coord i c).natAbs = 0
  · simp [e]
  exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr ((h i).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))))

def build (c : E m) := save fun i => save (AlgebraDots.matrix (constants (tower m).D) (coordinates (tower m).D c) i)

theorem right (c : E m) :
    BatchBuilder.Cells.mult (tower m).D c =
      Dense.network (Schedule.fin (r)) (Schedule.fin (r)) (List.nodup_finRange _)
        (List.nodup_finRange _) (build c) := by
  have eq : build c = fun i j => (tower m).D.coord i (c * (tower m).D.base j) := by
    funext i j
    simp only [build,save_eq,matrix_eq]
  rw [eq]
  rfl

def safe (n : ℕ) (gs : List (Gate (E m) R)) :=
  ∀ c z, Gate.scale c z ∈ gs →
    ∀ i j, ∀ xs : List ℤ, xs.Sublist (AlgebraDots.dot (constants (tower m).D i j) (coordinates (tower m).D c)) →
      xs.sum.natAbs < 2^(bits c + commonBits n + 1)

theorem all (le : Fourier.rank (orders m) ≤ 2^commonBits n) (gs : List (Gate (E m) R)) :
    safe n gs := by
  intro c _ _ i j xs sub
  have u : narrow (constants (tower m).D i j) 0 := fun k => tower_product _ i j k
  refine (dot_bound _ _ u (bits_ok c) le xs sub).trans_lt ?_
  rw [zero_add]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

def work (n : ℕ) (c : E m) :=
  let rows := List.finRange (r)
  (rows.map fun i => (rows.map fun j =>
    2*(AlgebraDots.dot (constants (tower m).D i j) (coordinates (tower m).D c)).length).sum).sum *
    (bits c + commonBits n + 1)^2

def charges (n : ℕ) (gs : List (Gate (E m) R)) : ℕ :=
  (gs.map fun g => match g with
    | .scale c _ => work n c
    | _ => 0).sum

def fee (a b : ℕ) := a * (a * (2*a)) * (b+1+a+1)^2

theorem work_eq (n : ℕ) (c : E m) :
    work n c = (r) * ((r) * (2*(r))) * (bits c + commonBits n + 1)^2 := by
  simp only [work,AlgebraDots.dot,List.length_map,List.length_finRange,List.map_const',List.sum_replicate_nat]

theorem charges_le (gs : List (Gate (E m) R)) {k : ℕ} (h : Small (tower m).D gs k)
    (dimle : Fourier.rank (orders m) ≤ a) (cb : commonBits n ≤ a) (bk : k ≤ b) :
    charges n gs ≤ gs.length * fee a b := by
  refine Cascade.Compile.sum_bounded gs _ ?_
  intro g hg
  cases g with
  | clear | add | sub => exact Nat.zero_le _
  | scale c i =>
    change work n c ≤ fee a b
    have le := (bits_le c (h c i hg)).trans (Nat.succ_le_succ bk)
    rw [work_eq,fee]
    exact Nat.mul_le_mul (Nat.mul_le_mul dimle (Nat.mul_le_mul dimle
      (Nat.mul_le_mul_left _ dimle))) (Nat.pow_le_pow_left
        (Nat.succ_le_succ (Nat.add_le_add le cb)) 2)

end Scales
end ThinMatmul.BudgetTransfer.Flat
