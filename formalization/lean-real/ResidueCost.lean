import ResidueSafe
import TraceBudget

/-! Uniform integer operation charges for tree evaluation. A product
pays for every partial sum. A root power pays for a full traversal of
the factor list and a table build even if the table is already present.
The scalar rate includes copying and reducing the resulting vector. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open SmoothOrders (orders)
open Cascade.Compile (Poly)
variable {M N t : ℕ}

def scalarFee (N : ℕ) := 12*(N+1)*(width N+width N+2*N+3)^2

def fee (N t : ℕ) : Expr M → ℕ
  | .int _ | .inv => scalarFee N
  | .rootPower p e => scalarFee N + Digits.cost (orders M) p e
  | .neg x => scalarFee N + fee N t x
  | .add x y => scalarFee N + fee N t x + fee N t y
  | .mul x y =>
    let T := Digits.table (orders M)
    let u := x.reduced (shift t)
    let v := y.reduced (shift t)
    scalarFee N + price (width N) N T u v + fee N t x + fee N t y

def digitCap (N : ℕ) :=
  (1+N^3+N)*((1+N*Digits.level N+2*(N+1)+16)*(N+N+5)^2)
def nodeCap (N : ℕ) :=
  scalarFee N + digitCap N + ceiling N (width N) N

theorem digit_le (hn : M ≤ N) {e : ℕ} (he : e.log2 ≤ N) :
    (1+M^3+M)*Digits.perEntry M e ≤ digitCap N := by
  have h := (Nat.log2_le_self M).trans hn
  unfold digitCap Digits.perEntry Digits.level
  gcongr

theorem fee_le (hm : 0 < M) (hn : M ≤ N) (t : ℕ)
    (x : Expr M) (xs : x.size ≤ N) : fee N t x ≤ x.size*nodeCap N := by
  have a : scalarFee N ≤ nodeCap N := by unfold nodeCap;omega
  induction x with
  | int k =>
    rw [fee,size,add_mul,one_mul]
    exact a.trans (Nat.le_add_right _ _)
  | inv => simpa only [fee,size,one_mul] using a
  | rootPower p e =>
    rw [size] at xs
    have b := (Digits.enumerate hm p e).2.2.2.2.trans (digit_le hn (by omega))
    rw [fee,size,add_mul,one_mul]
    unfold nodeCap
    omega
  | neg x hx =>
    rw [size] at xs
    rw [fee,size,add_mul,one_mul]
    exact Nat.add_le_add a (hx (by omega))
  | add x y hx hy =>
    rw [size] at xs
    rw [fee,size,add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add a (hx (by omega))) (hy (by omega))
  | mul x y hx hy =>
    rw [size] at xs
    simp only [fee,size,price_eq,add_mul,one_mul]
    refine Nat.add_le_add (Nat.add_le_add ?_ (hx (by omega))) (hy (by omega))
    have hr : arity M ≤ N := (rank_bound hm).trans hn
    have hc : ceiling (arity M) (width N) N ≤ ceiling N (width N) N := by
      unfold ceiling
      gcongr
    exact Nat.add_le_add (Nat.le_add_right _ _) hc

/-- Includes the shared table, choosing the modulus and final centering. -/
def total (N t : ℕ) (x : Expr M) :=
  Digits.tableCost (orders M) + scalarFee N + fee N t x + scalarFee N

def cap (N : ℕ) := digitCap N + scalarFee N + N*nodeCap N + scalarFee N

theorem total_le (hm : 0 < M) (hn : M ≤ N) (t : ℕ)
    (x : Expr M) (xs : x.size ≤ N) : x.total N t ≤ cap N := by
  have h := (Digits.table_bound hm).trans
    ((Nat.mul_le_mul_right _ (Nat.le_add_right (1+M^3) M)).trans
      (digit_le hn (by simp)))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right h _)
    ((fee_le hm hn t x xs).trans (Nat.mul_le_mul_right _ xs))) _

end ThinMatmul.IntegralAlgebra.Modular.Expr
