import ResidueFinishXDegree
import LedgerRoots

/-! Explicit page bounds. A maximum over all smaller orders allows
the polynomial envelope to be evaluated without extracting a degree
from an existence proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.Flat.Sweep.Trial BudgetTransfer.Flat Cascade.Compile

def envelope (U : ℕ) :=
  let edges := (3+6*U)*(U*(U+1))
  partsPrice U U +
    ((headers U U U + edges*each U (U+U) U U)*unit U U U U U U +
     (pageMaximum Digits.setupPrice U + edges*pageMaximum cap (axisSize U (U+U)+1)))

theorem envelope_poly : Poly envelope := by
  have c := Poly.constant
  have u := Poly.linear
  have a := u.add (c 1)
  have g := u.add u
  have b := (c 3).add ((c 6).mul u)
  have q := b.mul (u.mul a)
  have pair := ((u.mul u).add ((c 2).mul u)).add (c 12)
  have ax : Poly (fun U => axisSize U (U+U)) :=
    ((u.add (u.mul ((c 3).mul g))).add ((g.add (c 1)).mul pair)).add (g.mul (u.add (c 2)))
  have z := ax.add (c 1)
  have e : Poly (fun U => each U (U+U) U U) :=
    (((c 16).mul a).add ((c 12).mul z)).add
      ((c 1).add (u.mul ((c 4).add ((c 4).mul ((c 2).mul u)))))
  have hd : Poly (fun U => headers U U U) :=
    (((((c 32).mul a).mul a).add (((c 64).mul a).mul a)).add
      ((c 64).mul (a.power 2))).add ((((c 16).mul b).mul a).mul a)
  exact parts_poly.add (((hd.add (q.mul e)).mul unit_poly).add
    ((pageMaximum_poly Digits.setup_poly u).add (q.mul (pageMaximum_poly cap_poly z))))

theorem budget_le {M w h t d N P U : ℕ} (a : M ≤ U) (b : w ≤ U) (c : h ≤ U) (e : t ≤ U)
    (f : d ≤ U) (g : N ≤ U) (r : P ≤ U) : budget M w h t d N P ≤ envelope U := by
  have pa : partsPrice M w ≤ partsPrice U U := by
    unfold partsPrice onePrice listFee primeFee Digits.orderFee powFee divCost unitCost
    gcongr
  have hd : headers t d N ≤ headers U U U := by unfold headers;gcongr
  have un : unit M w h t d N ≤ unit U U U U U U := by
    dsimp only [unit,powFee,divCost,unitCost]
    gcongr
  have ax : axisSize M (h+t) ≤ axisSize U (U+U) := by unfold axisSize pairSize;gcongr
  have eachLe : each M (h+t) d N ≤ each U (U+U) U U := by unfold each;gcongr
  have ed : (3+6*d)*(N*(P+1)) ≤ (3+6*U)*(U*(U+1)) := by gcongr
  exact Nat.add_le_add pa (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add hd (Nat.mul_le_mul ed eachLe)) un)
    (Nat.add_le_add (Finset.le_sup (f:=Digits.setupPrice)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le a)))
      (Nat.mul_le_mul ed (Finset.le_sup (f:=cap)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.succ_le_succ ax)))))))
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
