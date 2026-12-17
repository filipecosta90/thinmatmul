import ResidueEval
import TowerModCost

/-! The word lengths needed by the residue operations are controlled
by the final height and the input length. In particular the partial
sums in each basis product obey the same width bound throughout the
tree. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open SmoothOrders (orders)
open BudgetTransfer.AlgebraDots
variable {M N t : ℕ}

def shift (t : ℕ) := 2^(t+1)
def width (N : ℕ) := N+N+3

theorem size_mod (hm : M ≤ N) (ht : t ≤ N) :
    M*shift t+1 ≤ 2^(width N) := by
  have hm' := hm.trans (Nat.lt_two_pow_self (n:=N)).le
  have h := Nat.mul_le_mul_right (shift t) hm'
  rw [shift,← pow_add] at h
  have z : 2^(N+(t+1)) < (2:ℕ)^(width N) :=
    Nat.pow_lt_pow_right (by decide) (by unfold width;omega)
  exact h.trans_lt z

/-- Width conditions before reducing the output at each arithmetic node. -/
def Safe (N t : ℕ) : Expr M → Prop
  | .int a => a.natAbs ≤ 2^(width N)
  | .inv => shift t ≤ 2^(width N)
  | .rootPower p e => narrow (Digits.vector (orders M) p e) 0 ∧ e < 2^(width N)
  | .neg x => x.Safe N t ∧ narrow (x.reduced (shift t)) (width N)
  | .add x y =>
    x.Safe N t ∧ y.Safe N t ∧ ∀ i,
      (x.reduced (shift t) i + y.reduced (shift t) i).natAbs ≤ 2^(width N+1)
  | .mul x y =>
    let T := Digits.table (orders M)
    let u := x.reduced (shift t)
    let v := y.reduced (shift t)
    let w := width N + width N + 2*N
    x.Safe N t ∧ y.Safe N t ∧ Limits T u v w ∧ narrow (product T u v) w

theorem safe (hm : 0 < M) (hn : M ≤ N) (ht : t ≤ N) (x : Expr M) (xs : x.size ≤ N) :
    x.Safe N t := by
  have q := size_mod hn ht
  have p : 0 < M*shift t+1 := Nat.succ_pos _
  have sm : M ≤ 2^N := hn.trans Nat.lt_two_pow_self.le
  induction x with
  | int a =>
    rw [size] at xs
    exact (Nat.lt_log2_self (n:=a.natAbs)).le.trans (Nat.pow_le_pow_right (by decide)
      (by unfold width; omega))
  | inv => exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)
  | rootPower part e =>
    rw [size] at xs
    exact ⟨(Digits.enumerate hm part e).2.2.2.1,Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold width;omega))⟩
  | neg x hx =>
    rw [size] at xs
    rw [Safe,value]
    exact ⟨hx (by omega),encode_narrow p q _⟩
  | add x y hx hy =>
    rw [size] at xs
    rw [Safe,value,value]
    exact ⟨hx (by omega),hy (by omega),fun i => (sum_safe p q _ _ i).1⟩
  | mul x y hx hy =>
    rw [size] at xs
    rw [Safe,value,value]
    exact ⟨hx (by omega),hy (by omega),product_safe hm p sm q _ _,residual_safe hm p sm q _ _⟩

end ThinMatmul.IntegralAlgebra.Modular.Expr
