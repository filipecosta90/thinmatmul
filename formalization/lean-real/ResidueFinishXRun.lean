import ResidueFinishXPlot

/-! All labels of all short columns are generated from two flat tables
for the full transform, in the order of the runtime split. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 7800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims formIssue)
open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded sendLeft sendRight rows)
open SingleRun.Spare (reserved)
open SpareCopies (coords)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

open ColumnX (Writes runParts)
variable {l r : Axes hm} {t : ℕ}

theorem plot_replace {p : ℕ → List Summary} {ds : List (List ℕ)}
    (h : r = l) (z : Decisions l) (q : Good n l) (x : Writes r n d t)
    (u : Plots (l:=r) (n:=n) (h.symm ▸ z) (h.symm ▸ q) x p ds) :
    Plots z q (Eq.mp (congrArg (fun k => Writes k n d t) h) x) p ds := by
  subst r
  exact u

theorem plot_partition (hn : 513 ≤ n) (hu : d ≤ n^5)
    (small : M ≤ 2^SmoothOrders.commonBits n) (z : Decisions l) (q : Good n l)
    (ls : List (Axes hm)) (h : ls.flatten = l) (fit : ∀ a ∈ ls, a.length ≤ d*ell n^2) :
    Plots z q (Eq.mp (congrArg (fun k => Writes k n d (ls.length+1)) h)
      (ColumnX.groupParts hn hu small ls (h.symm ▸ z) (h.symm ▸ q) fit))
      (Initial.Replay.GradeMeter.program n d ls) (ls.map dims) := by
  subst l
  exact plotted_groups hn hu small ls z q fit

theorem plotted_run (l : Axes hm) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (small : M ≤ 2^SmoothOrders.commonBits n) (pos : 0 < d)
    (z : Decisions l) (q : Good n l) :
    Plots z q (runParts l hn hu small pos z q).2.val
      (fun b => subgroups n d b l) ((BlockVariance.parts (d*ell n^2) l).map dims) := by
  have hp := Nat.mul_pos pos (Nat.pow_pos (Population.ell_pos n) (n:=2))
  have h := BlockVariance.parts_flat hp l
  exact @plot_partition M n d hm l hn hu small z q (BlockVariance.parts (d*ell n^2) l)
      h (BlockVariance.parts_short hp l)

theorem length_labels (l : Axes hm) (a : Decisions l) (q : Good n l) (e : B ≃ Fin b)
    (src : Address l B n d ↪ Fin N) (enough : b*padded n d*volume l ≤ N) :
    (listLabels l a q e src).length ≤ N := by
  rw [listLabels,flat,List.length_map]
  exact point_count l enough

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
