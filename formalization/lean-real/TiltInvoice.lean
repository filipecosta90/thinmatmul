import TiltStamp

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5600
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q M C L d t u v : ℕ} {A ρ : ℝ}

def ValidTilt (r : Tilting n q M L ρ A) :=
  ∀ u v (room : q ≤ u*v), VisitBound (r.batch u v room).val

def ValidOrdinary (r : Realized n q L ρ A) :=
  ∀ u v (room : q ≤ u*v), VisitBound (r.batch u v room).val

theorem networkTilt (D : Entry n) (h : D.WideValid d C L M ρ) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (pos : 1 ≤ M) (hk : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (p : WideList.Parameters n (Φ n) q t d)
    (large : finalCost C + wideAllowance C ≤ A) (ha : 6*(L:ℝ)+4 ≤ A)
    (S : Funded (wideLimits n q (D.I^t) (D.x^t) (D.y^t) M C) n q
      (D.I^t) (D.x^t) (D.y^t) (D.k^t))
    (w : ∀ u v room, VisitBound (S.networks u v room).val) :
    ValidTilt (D.buildWide h hn hm pos hk lo hi p S large ha) := by
  unfold Entry.buildWide Funded.tilt
  exact w

theorem certifiedTilt (D : Entry n) (h : D.WideValid d C L M ρ) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (pos : 1 ≤ M) (hk : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (p : WideList.Parameters n (Φ n) q t d)
    (large : finalCost C + wideAllowance C ≤ A) (ha : 6*(L:ℝ)+4 ≤ A) :
    ValidTilt (D.buildWide h hn hm pos hk lo hi p (D.fundedWide h hn hm p (fun i _ =>
      (D.cell i).2.wideSourceCode hn hm pos p h.fits (h.data i))) large ha) := by
  refine networkTilt D h hn hm pos hk lo hi p large ha _ ?_
  intro u v room
  exact D.issued u v room h hn hm p (fun i _ =>
    (D.cell i).2.wideSourceCode hn hm pos p h.fits (h.data i))

theorem rewrapped (D : Entry n) (h : D.Valid d C L ρ) (hn : 513 ≤ n)
    (hk : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d)
    (g : IntegerCode n q (D.I^t) (D.x^t) (D.y^t) (D.k^t) (finalCost C))
    (w : ∀ u v room, VisitBound (g.batch u v room).val) :
    ValidOrdinary (D.rewrap h hn hk lo hi p g) := by
  unfold Entry.rewrap
  exact w

theorem certifiedOrdinary (D : Entry n) (h : D.Valid d C L ρ) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d) :
    ValidOrdinary (D.buildAny h hn hc hk lo hi p) := by
  unfold Entry.buildAny
  rw [actual_eq D h]
  exact rewrapped D h hn hk lo hi p _ (fun _ _ room => D.visits h hn hc p room)

theorem invoiceTilt (r : Cascade.Compile.Guarded.First.Lookup n M L ρ A)
    (h : ∀ q hq, ValidTilt (r q hq)) : Cascade.Compile.Guarded.First.Issued r :=
  fun q hq u v room => h q hq u v room

theorem invoiceOrdinary (r : Cascade.Compile.Reader n L ρ A)
    (h : ∀ q hq, ValidOrdinary (r q hq)) : Cascade.Compile.Writes r :=
  fun q hq u v room => h q hq u v room

end ThinMatmul.BudgetTransfer.Flat
