import TrialModulus

/-! Uniformity in the retained scale and in the prime follows by
composition of the explicit list and unary arithmetic costs. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open Cascade.Compile SmoothOrders
variable {R r s t n l w k z : ℕ} {α β : Type}

theorem modulus_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun i => modulusFee (f i)) := by
  have c := Poly.constant
  have a := h.add (c 1)
  have b := h.add (c 2)
  have unit := (c 32).mul (((b.mul b).add h).add (c 2))
  have dvd := (a.mul (unit.add (c 2))).add (c 1)
  have prime := (h.mul ((dvd.add unit).add (c 2))).add unit
  have list := a.mul ((((prime.add dvd).add (c 1)).add unit).add (c 4))
  have pow := (h.mul unit).add (c 1)
  have log := h.mul ((pow.add unit).add (c 4))
  have fact := (h.mul (((pow.add dvd).add (c 2)).add (c 4))).add pow
  have quota := (h.mul (unit.add (c 4))).add ((c 32).mul unit)
  have digits := (log.add log).add ((c 32).mul unit)
  have fit := (((quota.add digits).add dvd).add list).add ((c 8).mul unit)
  have ord := h.mul (fit.add (c 4))
  have parts := (list.add (a.mul ((fact.add ((c 40).mul unit)).add (c 2)))).add (c 2)
  have len := h.mul ((ord.add fit).add (c 2))
  have acc := ((dvd.add len).add parts).add ((c 4).mul unit)
  have cand := h.mul (acc.add (c 4))
  have last := (h.mul ((ord.add dvd).add (c 2))).add ((c 2).mul unit)
  exact (cand.add (h.mul (last.add (c 4)))).add unit

def radius (N : ℕ) :=
  let u := 8*N
  2*u^5 + 52*u*u + u + u^26 + 2 + u^4*(u^26+2)

theorem radius_poly : Poly radius := by
  have u := (Poly.constant 8).mul Poly.linear
  have a := u.power 26
  have c := Poly.constant
  exact ((((((c 2).mul (u.power 5)).add (((c 52).mul u).mul u)).add u).add a).add
    (c 2)).add ((u.power 4).mul (a.add (c 2)))

theorem big (hn : 513 ≤ n) {N : ℕ} (h : n ≤ 8*N) : Room n (radius N) := by
  have lo : (8*N)^26+2 ≤ radius N := by dsimp only [radius]; omega
  have up : 0 < n := by omega
  have sm : n^26 ≤ (8*N)^26 := Nat.pow_le_pow_left h _
  refine ⟨by omega,by dsimp only [radius];omega,?_,?_,by omega,?_⟩
  · exact (Nat.pow_le_pow_right up (show 2 ≤ 26 by decide)).trans (by omega)
  · exact (Nat.pow_le_pow_right up (show 20 ≤ 26 by decide)).trans (by omega)
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.add_le_add_right sm _)).trans
    (Nat.le_add_left _ _)

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
