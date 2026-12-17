import SeedEmit
import SeedWrap
import StartExport

/-! Materialization of the active page and all coefficient tables given
the sparse implementations of the individual groups. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders SingleRun ShortListScale IntegerChoice
open PackedBranch.Parallel (Flow)
open ChainRows
variable {n d L t N : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}
  (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (g : Marks hn d L j) (i : choices n)

abbrev Jobs := (plan hl hd hu g).CompiledGroups (code hd hu i) (crop hd hu i)
  (2^(1001*d)) (Packed.due n d 1001 (paddedAt (padding (script hn d j) i))) (n^210)

def generated (jobs : Jobs hl hd hu g i) : Kits hl hd hu g i := by
  let b := plan hl hd hu g
  let R := code (hn:=hn) (j:=j) hd hu i
  let pick : Flow.Crop.Selector (K R.1) := LiveCap.Inventory.select R.1 hn (Adaptive.zero (binary j n n))
  have cap : 2*(36*1001+120100)+8 ≤ scaleCost L/2 := by unfold scaleCost; omega
  have order := (order_code (script hn d j) hn (by simp) b.path.built.hd hu).2.2.1 i
  exact ⟨b.compose R pick (b.launch R pick (C:=scaleCost L) (by omega)
    (Nat.pow_le_pow_right (by omega) (by omega)) jobs)
    (b.chain_paid _ order (fun _ => stageLimit n 1001) le_rfl cap
    (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩)),rootProgram hl hd hu g i⟩

def Paid.generate (h : Paid n t L) (hl : 184921 ≤ L) (N : ℕ)
    (active : ∀ (j : Aspect n t) (a : PageIndex n N) (i : choices n),
      let hd : Φ n ≤ depth a := (depthIndex a).property
      let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
      Jobs hl hd hu (h.job j.val j.property _ hd hu) i) :
    Input n t L N :=
  h.build hl N fun j a i => generated hl (depthIndex a).property
    (Nat.le_of_lt_succ (depthIndex a).val.isLt) _ i (active j a i)

end ThinMatmul.BudgetTransfer.Flat
