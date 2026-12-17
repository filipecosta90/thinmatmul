import ResidueFinishXIssue

/-! A record for each actual short-column issue, in execution order.
The two arbitrary connecting wires are retained separately from the
computed matrix entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open ColumnX (Writes Good padded volume sendLeft sendRight ordered splitDec groupParts runParts)
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (formIssue combine)
open Population (ell)
variable {M n d s t N : ℕ} {hm : 0 < M} {l r : Axes hm}

def Linked (hm : 0 < M) (n d : ℕ) (a : List Summary) (fs : StepList hm (Fin N) (Initial.width n)) :=
  ∃ rs, List.Forall₂ (Leaf hm n d) a rs ∧ rs.flatten = fs

theorem Linked.pair {a b : List Summary} {x y : StepList hm (Fin N) (Initial.width n)}
    (u : Linked hm n d a x) (v : Linked hm n d b y) : Linked hm n d (a++b) (x++y) := by
  obtain ⟨rs,h,rfl⟩ := u
  obtain ⟨ss,k,rfl⟩ := v
  refine ⟨rs++ss,?_,List.flatten_append⟩
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e ih

theorem Linked.bill {a : List Summary} {x : StepList hm (Fin N) (Initial.width n)}
    (u : Linked hm n d a x) :
    (a.map (shortBill hm n d)).sum ≤ a.length * shortLimit M n N := by
  obtain ⟨rs,h,rfl⟩ := u
  induction h with
  | nil => simp
  | cons e _ ih =>
    obtain ⟨_,_,_,_,_,_,_,paid⟩ := e
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_*_)]
    exact Nat.add_le_add paid ih

def Aligned (x : Writes l n d t) (plan : ℕ → List Summary) : Prop :=
  ∀ {B : Type} {b N : ℕ} (e : B ≃ Fin b) (src dst : ColumnX.Address l B n d ↪ Fin N)
    (enough : b*padded n d*volume l ≤ N),
    Linked hm n d (plan b) (x B b N e src dst enough).val.fs ∧ (plan b).length = t

theorem issue_leaf (a : Decisions l) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (small : M ≤ 2^SmoothOrders.commonBits n) (q : Good n l) (fit : l.length ≤ d*ell n^2) :
    Aligned (ColumnX.leaf l a hn hu small q fit) (fun b => [formIssue l n d b]) := by
  intro B b N e src dst enough
  exact ⟨⟨[_],.cons (issue l a hn hu q fit e src dst enough) .nil,by simp [ColumnX.leaf]⟩,rfl⟩

theorem pair (dl : Decisions l) (dr : Decisions r) (ql : Good n l) (qr : Good n r)
    (x : Writes l n d s) (y : Writes r n d t) {a b : ℕ → List Summary}
    (ax : Aligned x a) (by' : Aligned y b) :
    Aligned (Writes.pair l r dl dr x y ql qr) (combine l r a b) := by
  intro B u N e src dst enough
  have size : u*padded n d*(volume l*volume r) ≤ N := by
    simpa only [volume,List.map_append,List.prod_append] using enough
  have fitL : u*volume r*padded n d*volume l ≤ N := (le_of_eq (by ac_rfl :
    u*volume r*padded n d*volume l = u*padded n d*(volume l*volume r))).trans size
  have fitR : u*volume l*padded n d*volume r ≤ N := (le_of_eq (by ac_rfl :
    u*volume l*padded n d*volume r = u*padded n d*(volume l*volume r))).trans size
  let left := (e.prodCongr (ordered r dr qr)).trans finProdFinEquiv
  let right := (e.prodCongr (ordered l dl ql)).trans finProdFinEquiv
  have c := by' right (sendRight l r src) (sendRight l r dst) fitR
  have g := ax left (sendLeft l r dst) (sendLeft l r dst) fitL
  exact ⟨c.1.pair g.1,by rw [combine,List.length_append,c.2,g.2,Nat.add_comm]⟩

theorem recast {l : Axes hm} {a : ℕ → List Summary} (e : s = t)
    (x : Writes l n d t) (h : Aligned x a) :
    Aligned (Eq.mpr (congrArg (Writes l n d) e) x) a := by
  subst s
  exact h

theorem column_groups (hn : 513 ≤ n) (hu : d ≤ n^5)
    (small : M ≤ 2^SmoothOrders.commonBits n)
    (ls : List (Axes hm)) (z : Decisions ls.flatten)
    (q : Good n ls.flatten) (fit : ∀ a ∈ ls, a.length ≤ d*ell n^2) :
    Aligned (groupParts hn hu small ls z q fit) (Initial.Replay.GradeMeter.program n d ls) := by
  induction ls with
  | nil =>
    exact issue_leaf z hn hu small q (Nat.zero_le _)
  | cons l ls ih =>
    have h : Good n l := fun u e => q _ (List.mem_append_left _ e)
    have j : Good n ls.flatten := fun u e => q _ (List.mem_append_right _ e)
    let v := splitDec l ls.flatten z
    have a : Aligned _ _ := issue_leaf v.1 hn hu small h (fit _ List.mem_cons_self)
    have b : Aligned _ _ := ih v.2 j (fun u e => fit _ (List.mem_cons_of_mem _ e))
    have w : Aligned _ _ := pair v.1 v.2 h j _ _ a b
    rw [groupParts,Initial.Replay.GradeMeter.program]
    intro B b N e src dst enough
    exact recast (Nat.add_comm (ls.length+1) 1) _ w e src dst enough

theorem replaceAxes {l r : Axes hm} {a : ℕ → List Summary}
    (e : l = r) (x : Writes l n d t) (h : Aligned x a) :
    Aligned (Eq.mp (congrArg (fun u => Writes u n d t) e) x) a := by
  subst r
  exact h

theorem column_run (l : Axes hm) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (small : M ≤ 2^SmoothOrders.commonBits n) (pos : 0 < d)
    (z : Decisions l) (q : Good n l) :
    Aligned (runParts l hn hu small pos z q).2.val
      (Initial.Replay.GradeMeter.program n d (BlockVariance.parts (d*ell n^2) l)) := by
  have hp := Nat.mul_pos pos (Nat.pow_pos (Population.ell_pos n) (n:=2))
  have h := BlockVariance.parts_flat hp l
  have v : Aligned _ _ := column_groups hn hu small (BlockVariance.parts (d*ell n^2) l)
    (h.symm ▸ z) (h.symm ▸ q) (BlockVariance.parts_short hp l)
  intro B b N e src dst enough
  exact replaceAxes h _ v e src dst enough
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
