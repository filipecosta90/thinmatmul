import MeshRoom
import ResidueRoots
import TowerAll

/-! The direct reader needs only forward and backward Fourier entries.
These are stored as a natural multiplier and one nonnegative exponent
at a divisor of the current modulus. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace
open Scale IntegralAlgebra SmoothOrders
open IntegralAlgebra.Modular (Expr)
open IntegralAlgebra.Modular.Expr (powers powers_size powers_eq)
open BudgetTransfer.AlgebraDots (coordinates)
open Cascade.Compile (Poly sum_bounded)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m w b e N : ℕ}

def scalarPower (a : ℕ) (l : List (Part m)) (e : ℕ) : Expr m :=
  .mul (.int (a:ℤ)) (powers e l)

theorem scalarPower_ok (hm : 0 < m) (a : ℕ) (l : List (Part m)) (e : ℕ) :
    (scalarPower a l e).eval hm =
      (extension hm).h.map ((a:E m) * RootSteps.combined l ^ e) := by
  rw [scalarPower,Expr.eval,Expr.eval,powers_eq,(extension hm).h.mul,(tower m).D.embed_nat]
  rfl

def terms (N : ℕ) := 1+(1+N)+((N+1)*(N*N+2)+1)

theorem terms_poly : Poly terms := by
  have c := Poly.constant
  have x := Poly.linear
  exact ((c 1).add ((c 1).add x)).add
    (((x.add (c 1)).mul ((x.mul x).add (c 2))).add (c 1))

theorem scalarPower_small (l : List (Part m)) (hl : l.length ≤ N+1)
    (a : ℕ) (ha : a ≤ N) (e : ℕ) (he : e ≤ N*N) :
    (scalarPower a l e).size ≤ terms N := by
  rw [scalarPower,Expr.size,Expr.size,powers_size,Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.add_le_add le_rfl ((Nat.log2_le_self _).trans ha)))
    (Nat.succ_le_succ (Nat.mul_le_mul hl
      (Nat.add_le_add_right ((Nat.log2_le_self _).trans he) 2)))

def compactParts (hm : 0 < m) (w : ℕ) : List (Part m) :=
  if h : 0 < w ∧ w ∣ m then shortParts hm h.1 h.2 else []

theorem compactParts_small (hm : 0 < m) (w : ℕ) (small : m ≤ N) :
    (compactParts hm w).length ≤ N+1 := by
  unfold compactParts
  split
  · rename_i h
    rw [(shortParts_spec hm h.1 h.2).2.2.1]
    have c : w.primeFactors ⊆ Finset.range (N+1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_of_dvd h.1 (Nat.mem_primeFactors.mp hi).2.1).trans
          ((Nat.le_of_dvd hm h.2).trans small)))
    exact (Finset.card_le_card c).trans (Finset.card_range _).le
  simp

def value (hm : 0 < m) (w a e : ℕ) := scalarPower a (compactParts hm w) e

def coefficient (hm : 0 < m) (w a e : ℕ) :=
  (a:E m) * RootSteps.combined (compactParts hm w) ^ e

theorem value_safe (hm : 0 < m) (w a e : ℕ) (ha : a ≤ 2^b) :
    Expr.Answers hm b (value hm w a e) (coefficient hm w a e) := by
  refine ⟨scalarPower_ok hm a _ e,?_⟩
  have hh : Height (orders m) (RootSteps.combined (compactParts hm w) ^ e) 1 :=
    ((RootSteps.combined_monomial (compactParts hm w)).pow e).height
  exact (hh.natural a).weaken (by simpa using ha)


def duty (hm : 0 < m) (N w a e : ℕ) :=
  Expr.solveCharge hm (terms N) N (value hm w a e)

def radial (hm : 0 < m) (N w a e : ℕ) :=
  Expr.solve hm N (value hm w a e)

theorem tariff : ∃ k : ℕ, ∀ {m N : ℕ} (hm : 0 < m) (_cap : m ≤ N)
    (w a e : ℕ) (_ : a ≤ N) (_ : e ≤ N*N),
    radial hm N w a e = coordinates (tower m).D (coefficient hm w a e) ∧
    duty hm N w a e ≤ (N+2)^k := by
  obtain ⟨k,K⟩ := Expr.solve_polynomial
  obtain ⟨t,T⟩ := (terms_poly.add (Poly.constant 2)).power k
  refine ⟨t,?_⟩
  intro m N hm cap w a e ha he
  have room : N ≤ terms N := by unfold terms; omega
  have safe := value_safe hm w a e (ha.trans Nat.lt_two_pow_self.le)
  obtain ⟨eq,_,bound⟩ := K hm (cap.trans room) room (value hm w a e)
    (scalarPower_small _ (compactParts_small hm w cap) a ha e he) _ safe.1 safe.2
  exact ⟨eq,bound.trans (T N)⟩

end ThinMatmul.Aspect.Mesh.Trace
