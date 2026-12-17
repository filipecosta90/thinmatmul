import OuterLicensed

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open IntegralAlgebra.Initial.Replay
open Cascade.Compile (Poly)
open PackedBranch (Job Dots Shapes Plan)
open LiveCap Inventory
open WindowPower SpareCopies
variable {n t L D N m s d : ℕ} {hn : 513 ≤ n} {z : Adaptive} {plain : Bool}
    {V : PackedBranch.Dots} {jobs : List PackedBranch.Job} {F G : PackedBranch.Shapes s} {q : PackedBranch.Plan s jobs F G}
    (hm : 0 < m) (b : Packed L (Adaptive.traces hn d z) plain)

namespace Paid
open ChainRows.Prefix.Outer (Journey licensed)
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)


include deg in
theorem rowSetup :
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := route hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  ∃ pay : List ℕ, pay.sum = h.rowBill hl j a i ∧ pay.sum ≤ rowLimit L D N ∧
    ∃ nd : (Ports.inputs b).slots.entries.Nodup,
      Journey R.1 (depth a) (Ports.inputs b).slots nd b.path.built.path pay := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := route hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  obtain ⟨pay,eq,ok⟩ := licensed R.1 b
  exact ⟨pay,eq,eq.le.trans (h.rowBill_le hl deg j a i),ok⟩

end Paid
end ThinMatmul.BudgetTransfer.Flat
