import TiltPlain

/-! The two zero-tilt steps only construct the depth requested by
the current trial. Shape labels occur exclusively in the proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain RunLoans
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q C d t L : ℕ} {ρ : ℝ}

theorem Entry.agreement (D : Entry n) (h : D.Valid d C L ρ) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d) :
    D.buildAny h hn hc hk lo hi p = D.build h hn hc hk lo hi p := by
  unfold Entry.buildAny
  rw [actual_eq D h]
  unfold Entry.rewrap Entry.build
  rfl

end ThinMatmul.BudgetTransfer.Flat
