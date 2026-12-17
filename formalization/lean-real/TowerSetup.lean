import TowerFactors
import TowerModCost

/-! From a positive integer alone, execute the common-order scan and build
the full structure table on its result. The guarded polynomial degree is
independent of the modulus, scale and prime. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ThinMatmul.IntegralAlgebra.Digits
open BudgetTransfer.Flat.Sweep.Trial SmoothOrders Cascade.Compile
open BudgetTransfer.AlgebraDots
open Fourier (Order rank)
variable {M N : ℕ}

def setupPrice (M : ℕ) := factorPrice M + (1 + M^3)*perEntry M 0

def stage (l : List Order) :=
  (⟨l,table l⟩ : Σ s : List Order, Table (rank s))

def setup (M : ℕ) (hm : 0 < M) : Run (stage (orders M)) (setupPrice M) := by
  let a := factor M hm
  refine ⟨(stage a.out.1,a.out.2 + tableCost a.out.1),congrArg stage a.ok,?_⟩
  exact Nat.add_le_add a.paid (by rw [a.ok]; exact table_bound hm)

theorem setup_poly : Poly setupPrice := by
  have c := Poly.constant
  have m := Poly.linear
  have l : Poly level :=
    ((((m.add (c 6)).add ((c 1).add (m.mul (m.add (c 8))))).add (c 6)).add (c 12))
  have s := (((c 1).add (m.mul l)).add ((c 2).mul (m.add (c 1)))).add (c 16)
  have log : Poly (fun M => M.log2) := by
    refine ⟨1,fun j => ?_⟩
    rw [pow_one]
    exact (Nat.log2_le_self j).trans (Nat.le_add_right _ _)
  have p : Poly (fun M => perEntry M 0) :=
    s.mul (((log.add (c 0)).add (c 5)).power 2)
  exact (factorPrice_poly m).add (((c 1).add (m.power 3)).mul p)

theorem setup_degree : ∃ k : ℕ, ∀ {M N : ℕ} (hm : 0 < M), M ≤ (8*N)^5 →
    (setup M hm).out.1 = ⟨orders M,constants (tower M).D⟩ ∧
    (setup M hm).out.2 ≤ (N+2)^k := by
  obtain ⟨a,h⟩ := setup_poly
  obtain ⟨k,g⟩ := ((((Poly.constant 8).mul Poly.linear).power 5).add (Poly.constant 2)).power a
  refine ⟨k,?_⟩
  intro M N hm le
  refine ⟨(setup M hm).ok.trans ?_,
    (setup M hm).paid.trans ((h M).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right le 2) a).trans (g N)))⟩
  rw [stage,table_eq]
  rfl

end ThinMatmul.IntegralAlgebra.Digits
