import WindowCombined
import SeedSupply

/-! Produce the complete certified page archive from each of the
finite stopping indices. No selected split program is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders SingleRun ShortListScale IntegerChoice
open PackedBranch.Parallel (Flow)
open LiveCap.Computed
open ChainRows
variable {n d L t N : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}
  (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (g : Marks hn d L j) (i : choices n)

def jobs : Jobs hl hd hu g i := by
  let b := plan hl hd hu g
  let R := code (hn:=hn) (j:=j) hd hu i
  have order := (order_code (script hn d j) hn (by simp) b.path.built.hd hu).2.1 i
  intro s bs F G group member I seen reg issued
  exact b.materialize R order (M:=1001) le_rfl (route_timed hl hd hu g)
    (Storage.stamped hn b.path.built.hd hu (Adaptive.zero (binary j n n))) group member I seen reg issued

def Paid.kits (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t) (a : PageIndex n N)
    (i : choices n) :
    let hd : Φ n ≤ depth a := (depthIndex a).property
    let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
    Kits hl hd hu (h.job j.val j.property _ hd hu) i :=
  generated hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt) _ i
    (jobs hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt) _ i)

def Paid.archive (h : Paid n t L) (hl : 184921 ≤ L) (N : ℕ) : Input n t L N :=
  h.generate hl N fun _j a i => jobs hl (depthIndex a).property
    (Nat.le_of_lt_succ (depthIndex a).val.isLt) _ i

end ThinMatmul.BudgetTransfer.Flat
