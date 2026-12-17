import TiltAgreement
import CatalogMenu

/-! Each ordinary program reads exactly the page priced in singleFee. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain RunLoans
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q C d t L : ℕ} {ρ : ℝ}


theorem Entry.identical {a b : Entry n} (x : a.Valid d C L ρ) (y : b.Valid d C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d) (eq : b = a) :
    a.buildAny x hn hc hk lo hi p = b.build y hn hc hk lo hi p := by
  subst b
  exact a.agreement x hn hc hk lo hi p

theorem Paid.packed_reader (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t) :
    h.plainReader hl j = (h.point hl j).packed := by
  funext q hq
  let r := h.catalog hl j
  let i := Book.select h.large q hq
  have eq : (flatten r).row = fun t => page (r.row t) :=
    get_record (depths n) (fun t => page (r.row t))
  have e := (congrFun eq i).trans (h.represents hl j i).choose_spec
  unfold Paid.plainReader Cascade.Compile.Station.packed Book.build
  dsimp only
  exact Entry.identical _ _ _ _ _ _ _ _ e

end ThinMatmul.BudgetTransfer.Flat
