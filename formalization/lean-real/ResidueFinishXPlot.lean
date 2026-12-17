import ResidueFinishXDraw

/-! The numeric label algorithm follows precisely the two runtime
projections of each recursive pair, including its empty final issue. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims formIssue)
open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded sendLeft sendRight rows)
open SingleRun.Spare (reserved)
open SpareCopies (coords)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

open ColumnX (Writes splitDec groupParts runParts)
open Initial.Replay.GradeMeter (combine)
variable {l r : Axes hm} {t : ℕ}

def Plots (z : Decisions l) (q : Good n l) (x : Writes l n d t)
    (plan : ℕ → List Summary) (digits : List (List ℕ)) :=
  ∀ {B : Type} {b N : ℕ} (e : B ≃ Fin b) (src dst : Address l B n d ↪ Fin N)
      (enough : b*padded n d*volume l ≤ N),
    Correspond hm n d (plan b)
      (draw n d N digits b (listLabels l z q e src) (listLabels l z q e dst))
      (x B b N e src dst enough).val.fs

theorem plotted_pair (z : Decisions (l++r)) (q : Good n (l++r)) (dl : Decisions l) (dr : Decisions r)
    (ql : Good n l) (qr : Good n r) (x : Writes l n d 1) (y : Writes r n d t)
    {p : ℕ → List Summary} {ds : List (List ℕ)} (rad : ds.flatten.prod = volume r)
    (ax : ∀ {B : Type} {b N : ℕ} (e : B ≃ Fin b) (u : Address l B n d ↪ Fin N)
      (enough : b*padded n d*volume l ≤ N), Correspond hm n d [formIssue l n d b]
      [emit n d N b (dims l) (listLabels l dl ql e u) (listLabels l dl ql e u)]
      (x B b N e u u enough).val.fs)
    (ay : Plots dr qr y p ds) :
    Plots z q (Writes.pair l r dl dr x y ql qr)
      (combine l r (fun b => [formIssue l n d b]) p) (dims l::ds) := by
  intro B u N e src dst enough
  have size : u*padded n d*(volume l*volume r) ≤ N := by
    simpa only [volume,List.map_append,List.prod_append] using enough
  have fitL : u*volume r*padded n d*volume l ≤ N := (le_of_eq (by ac_rfl :
    u*volume r*padded n d*volume l = u*padded n d*(volume l*volume r))).trans size
  have fitR : u*volume l*padded n d*volume r ≤ N := (le_of_eq (by ac_rfl :
    u*volume l*padded n d*volume r = u*padded n d*(volume l*volume r))).trans size
  let left := (e.prodCongr (ordered r dr qr)).trans finProdFinEquiv
  let right := (e.prodCongr (ordered l dl ql)).trans finProdFinEquiv
  have c := ay right (sendRight l r src) (sendRight l r dst) fitR
  have g := ax left (sendLeft l r dst) fitL
  rw [draw]
  dsimp only
  rw [rad]
  simp only [ordinary,right_table l r z q dl dr ql qr e,
    left_table l r z q dl dr ql qr e]
  exact c.join g

theorem cards (ls : List (Axes hm)) : (ls.map dims).flatten.prod = volume ls.flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons,List.flatten_cons,List.prod_append,ih,ordinary]
    simp only [List.flatten_cons,volume,List.map_append,List.prod_append]

theorem plot_cast {a : ℕ → List Summary} {ds : List (List ℕ)} {z : Decisions l} {q : Good n l}
    {s : ℕ} (e : s = t) (x : Writes l n d t) (h : Plots z q x a ds) :
    Plots z q (Eq.mpr (congrArg (Writes l n d) e) x) a ds := by
  subst s
  exact h

theorem plotted_groups (hn : 513 ≤ n) (hu : d ≤ n^5)
    (small : M ≤ 2^SmoothOrders.commonBits n) (ls : List (Axes hm)) (z : Decisions ls.flatten)
    (q : Good n ls.flatten) (fit : ∀ a ∈ ls, a.length ≤ d*ell n^2) :
    Plots z q (groupParts hn hu small ls z q fit)
      (Initial.Replay.GradeMeter.program n d ls) (ls.map dims) := by
  induction ls with
  | nil =>
    intro B b N e src dst enough
    exact emit_issue [] z hn q (Nat.zero_le _) e src dst enough
  | cons l ls ih =>
    have h : Good n l := fun u e => q _ (List.mem_append_left _ e)
    have j : Good n ls.flatten := fun u e => q _ (List.mem_append_right _ e)
    let v := splitDec l ls.flatten z
    have b : Plots _ _ _ _ _ := ih v.2 j (fun u e => fit _ (List.mem_cons_of_mem _ e))
    have w : Plots _ _ _ _ _ := plotted_pair z q v.1 v.2 h j (ColumnX.leaf l v.1 hn hu small h
      (fit _ List.mem_cons_self)) _ (cards ls) (fun e u enough =>
        emit_issue l v.1 hn h (fit _ List.mem_cons_self) e u u enough) b
    rw [groupParts,Initial.Replay.GradeMeter.program]
    intro B b N e src dst enough
    exact plot_cast (Nat.add_comm (ls.length+1) 1) _ w e src dst enough

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
