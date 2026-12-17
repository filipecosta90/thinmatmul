import ResidueCost

/-! Exact signed coordinates for a bounded integral answer. The
price is polynomial in M, expression size and final bit length.
The ordered list of prime powers is an input to this procedure. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open Cascade.Compile (Poly)
open BudgetTransfer.AlgebraDots (coordinates)
variable {M N t : ℕ}

theorem cap_poly : Poly cap := by
  have c := Poly.constant
  have n := Poly.linear
  have l : Poly Digits.level :=
    (((n.add (c 6)).add ((c 1).add (n.mul (n.add (c 8))))).add (c 6)).add (c 12)
  have w : Poly width := (n.add n).add (c 3)
  have square := ((((w.add w).add ((c 2).mul n)).add (c 3))).power 2
  have a : Poly scalarFee := ((c 12).mul (n.add (c 1))).mul square
  have g : Poly digitCap :=
    (((c 1).add (n.power 3)).add n).mul
      (((((c 1).add (n.mul l)).add ((c 2).mul (n.add (c 1)))).add (c 16)).mul
        (((n.add n).add (c 5)).power 2))
  have b := (c 2).mul n
  have h : Poly nodeCap :=
    (a.add g).add (((n.mul ((n.mul b).add b)).add n).mul square)
  exact ((g.add a).add (n.mul h)).add a

theorem recover (hm : 0 < M) (hn : M ≤ N) (ht : t ≤ N) (x : Expr M)
    (xs : x.size ≤ N) (y : E M) (ok : x.eval hm = (extension hm).h.map y)
    (height : ∀ i, ((tower M).D.coord i y).natAbs ≤ 2^t) :
    x.decode (shift t) = coordinates (tower M).D y ∧ x.Safe N t ∧
      x.total N t ≤ cap N := by
  refine ⟨x.decode_eq hm _ y ok ?_,safe hm hn ht x xs,total_le hm hn t x xs⟩
  intro i
  have h := Nat.mul_le_mul_left 2 (height i)
  have p : 2*2^t = shift t := by rw [shift,pow_succ,mul_comm]
  exact Nat.lt_succ_of_le (h.trans (p.le.trans (Nat.le_mul_of_pos_left _ hm)))

theorem polynomial :
    ∃ k : ℕ, ∀ {M N t : ℕ} (hm : 0 < M), M ≤ N → t ≤ N →
      ∀ (x : Expr M), x.size ≤ N → ∀ y : E M, x.eval hm = (extension hm).h.map y →
      (∀ i, ((tower M).D.coord i y).natAbs ≤ 2^t) →
      x.decode (shift t) = coordinates (tower M).D y ∧ x.Safe N t ∧
        x.total N t ≤ (N+2)^k := by
  obtain ⟨k,lim⟩ := cap_poly
  refine ⟨k,?_⟩
  intro M N t hm hn ht x xs y ok height
  obtain ⟨eq,legal,paid⟩ := recover hm hn ht x xs y ok height
  exact ⟨eq,legal,paid.trans (lim _)⟩

end ThinMatmul.IntegralAlgebra.Modular.Expr
