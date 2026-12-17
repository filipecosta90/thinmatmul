import ResidueFinishXRouted

/-! Budget the two full scans at each consumer plus the quadratic
arithmetic for each interleaving in the source table. The setup
allowance for a root order is free in a short-column issue, which
recovers its digit factors directly from the form. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.Flat.Sweep.Trial BudgetTransfer.Flat Cascade.Compile

def bridgeFee (U Z N c : ℕ) :=
  (2*N*Z + Z*(c+1)^2)*unitCost U

theorem bridgeFee_le {U Z N c : ℕ} (hz : Z ≤ U) (hn : N ≤ U) (hc : c+1 ≤ U) :
    bridgeFee U Z N c ≤ partsPrice U U := by
  have t : 2*N*Z + Z*(c+1)^2 ≤ 2*U*U + U*U^2 := by gcongr
  have le : 2*U*U + U*U^2 ≤ (U+1)*(U*(U+U) + U*(U+U)) := by
    nlinarith [Nat.zero_le (U^3)]
  have cost : (U+U)*unitCost U ≤ powFee U + divCost U + 2 + 4 := by
    unfold powFee divCost
    rw [Nat.add_mul,Nat.succ_mul]
    have a := Nat.mul_le_mul_left U (Nat.le_add_right (unitCost U) 2)
    omega
  have pay : U*(U+U)*unitCost U ≤ Digits.orderFee U := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left U cost).trans (Nat.le_add_right _ _)
  apply (Nat.mul_le_mul_right _ (t.trans le)).trans
  rw [Nat.mul_assoc (U+1),Nat.add_mul (U*(U+U))]
  exact (Nat.mul_le_mul_left (U+1) ((Nat.add_le_add pay pay).trans
    (Nat.le_add_right _ 3))).trans (Nat.le_add_left _ _)

theorem plus_setup {M w h t d N P U : ℕ} (a : M ≤ U) (b : w ≤ U) (c : h ≤ U) (e : t ≤ U)
    (f : d ≤ U) (g : N ≤ U) (r : P ≤ U) : partsPrice U U + price M w h t d N P ≤ envelope U := by
  have hd : headers t d N ≤ headers U U U := by unfold headers;gcongr
  have un : unit M w h t d N ≤ unit U U U U U U := by
    dsimp only [unit,powFee,divCost,unitCost]
    gcongr
  have ax : axisSize M (h+t) ≤ axisSize U (U+U) := by unfold axisSize pairSize;gcongr
  have eachLe : each M (h+t) d N ≤ each U (U+U) U U := by unfold each;gcongr
  have ed : (3+6*d)*(N*(P+1)) ≤ (3+6*U)*(U*(U+1)) := by gcongr
  exact Nat.add_le_add le_rfl (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add hd (Nat.mul_le_mul ed eachLe)) un)
    (Nat.add_le_add (Finset.le_sup (f:=Digits.setupPrice)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le a)))
      (Nat.mul_le_mul ed (Finset.le_sup (f:=cap)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.succ_le_succ ax)))))))
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
