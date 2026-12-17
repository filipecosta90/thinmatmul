import TiltLedger

/-! The integer list and the batches below use the same prime data. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q I x y k M C L : ℕ} {A ρ : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))


open Real

@[macro_inline] def Funded.tilt (S : Funded (wideLimits n q I x y M C) n q I x y k)
    (hn : 513 ≤ n) (hq : Φ n ≤ q) (hp : 1 ≤ M) (large : finalCost C + wideAllowance C ≤ A)
    (fit : Fits I x y k)
    (copies : |logb 2 I - 2*L*q*scale n| ≤ A*q)
    (rows : |logb 2 x - 2*(1-ρ)*n*q| ≤ A*q)
    (cols : |logb 2 y - 2*ρ*n*q| ≤ A*q)
    (width : |logb 2 k - 2*ρ*(1-ρ)*(n+2*(M:ℝ))*q| ≤ A*q) : Tilting n q M L ρ A := by
  have ha := (Nat.cast_nonneg (α:=ℝ) _).trans (overhead_big C)
  let F : Formula := ⟨I,x,y,k,_,_,merge S.ps⟩
  have bounds := weighted_cost (zero_le_one.trans tilt_at_least_one)
    tilt_at_least_one hn hq ha fit.fits S.ok
  refine ⟨F,⟨S.ok.exact_list,fit,copies,rows,cols,width,list_wide (F:=F) bounds hp large⟩,?_⟩
  intro u v room
  let selected := S.networks u v room
  let G := selected.val
  refine ⟨G,?_⟩
  obtain ⟨xg,yg,zg,h⟩ := selected.property
  refine ⟨xg,yg,zg,?_⟩
  have cap := weighted_network (S:=tiltMultiplier n q M C) (F:=tiltMultiplier n q M C)
    tilt_at_least_one hn hq ha fit.fits u v G.first.cost G.right.cost G.decode.cost h
  have le : finalCost C ≤ A := by
    unfold wideAllowance at large
    linarith [Nat.cast_nonneg (α:=ℝ) C]
  refine ⟨cap.1.trans ?_,cap.2.trans (mul_le_mul_of_nonneg_left (raise_cost le q) area_pos)⟩
  rw [mul_assoc, mul_comm (tiltMultiplier _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (wide_factor_le large) (mul_nonneg (by positivity) area_pos)

end ThinMatmul.BudgetTransfer
