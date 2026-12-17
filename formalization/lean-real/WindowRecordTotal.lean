import WindowRecord
import ResidueFinish

/-! Metered evaluation of a complete page. In addition to the
per-expression cost, the basis table is charged explicitly so that
even a page with no input columns has its setup accounted for. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch Modular BudgetTransfer.AlgebraDots
open SmoothOrders (orders)
variable {m B P u v N : ℕ} {X Y : Type} {hm : 0 < m}

def pageLimit (P N : ℕ) :=
  (P+1)*(P+1)*(2*(Expr.cap N + N)+12)+Expr.cap N

def priced (B N : ℕ) (x : X ≃ Fin u) (y : Y ≃ Fin v) (p : Y → X → Expr m)
    (place : ℕ → ℕ → ℕ) : Numbers m × ℕ :=
  let a := measure B x y p (Expr.total N B) fun j i => place j.val i.val
  (a.1,a.2 + Digits.tableCost (orders m))

theorem priced_ok (x : X ≃ Fin u) (y : Y ≃ Fin v) (F : Y → X → K hm)
    (h : ∀ i j, Bound (2^B) (F i j)) (p : Y → X → Expr m) (ok : ∀ i j, (p i j).eval hm = F i j)
    (le : v ≤ u) (room : u ≤ P) (small : m ≤ N) (bit : B ≤ N)
    (size : ∀ j i, (p j i).size ≤ N) (place : ℕ → ℕ → ℕ)
    (hp : ∀ j i, place j i ≤ N) :
    (priced B N x y p place).1 = (record x y F).coordinates ∧
    (priced B N x y p place).2 ≤ pageLimit P N ∧ ∀ j i, (p j i).Safe N B := by
  have lim (j i) := Expr.recover hm small bit (p j i) (size j i)
    (integral hm (F j i)) ((ok j i).trans (lift (h j i)).1.symm) (lift (h j i)).2
  refine ⟨measure_eq x y F h p ok _ _,?_,fun j i => (lim j i).2.1⟩
  have tag : Digits.tableCost (orders m) ≤ Expr.cap N := by
    have t := (Digits.table_bound hm).trans
      ((Nat.mul_le_mul_right _ (Nat.le_add_right (1+m^3) m)).trans
        (Expr.digit_le small (by simp)))
    exact t.trans (by unfold Expr.cap;omega)
  have b := bill_cap x y B p (Expr.total N B) (fun j i => place j.val i.val)
    (P:=Expr.cap N+N)
    (fun j i => (lim j i).2.2.trans (Nat.le_add_right ..))
    (fun j i => (hp j i).trans (Nat.le_add_left ..))
  exact Nat.add_le_add (b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.succ_le_succ room) (Nat.succ_le_succ (le.trans room))))) tag

open Cascade.Compile (Poly)
theorem pageLimit_poly {P N : ℕ → ℕ} (p : Poly P) (n : Poly N) :
    Poly (fun i => pageLimit (P i) (N i)) := by
  have cap : Poly (fun i => Expr.cap (N i)) := by
    obtain ⟨k,h⟩ := Expr.cap_poly
    obtain ⟨d,u⟩ := (n.add (Poly.constant 2)).power k
    exact ⟨d,fun i => (h _).trans (u i)⟩
  have a := p.add (Poly.constant 1)
  exact ((a.mul a).mul (((Poly.constant 2).mul (cap.add n)).add (Poly.constant 12))).add cap

end ThinMatmul.IntegralAlgebra.Recover
