import ResidueFinishXBundle

/-! Charge both structural maps in every short issue of each actual
column, including the last issue on the empty list of axes. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open ColumnX (Good padded volume splitDec)
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (formIssue combine)
open Population (ell)
variable {M n d b N : ℕ} {hm : 0 < M}

theorem connected_groups (hn : 513 ≤ n) (hu : d ≤ n^5)
    (ls : List (Axes hm)) (z : Decisions ls.flatten)
    (q : Good n ls.flatten) (fit : ∀ a ∈ ls, a.length ≤ d*ell n^2)
    (enough : b * padded n d * volume ls.flatten ≤ N) :
    ((Initial.Replay.GradeMeter.program n d ls b).map (connectedFee hm n d N)).sum ≤
      (ls.length+1)*shortLimit M n N := by
  induction ls generalizing b with
  | nil =>
    simpa only [Initial.Replay.GradeMeter.program,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,List.length_nil,zero_add,one_mul] using
      (connected [] z hn hu q (Nat.zero_le _) enough)
  | cons l ls ih =>
    have h : Good n l := fun u e => q _ (List.mem_append_left _ e)
    have j : Good n ls.flatten := fun u e => q _ (List.mem_append_right _ e)
    let v := splitDec l ls.flatten z
    let r := ls.flatten
    have size : b*padded n d*(volume l*volume r) ≤ N := by
      simpa only [r,List.flatten_cons,volume,List.map_append,List.prod_append] using enough
    have fitL : b*volume r*padded n d*volume l ≤ N := (le_of_eq (by ac_rfl :
      b*volume r*padded n d*volume l = b*padded n d*(volume l*volume r))).trans size
    have fitR : b*volume l*padded n d*volume r ≤ N := (le_of_eq (by ac_rfl :
      b*volume l*padded n d*volume r = b*padded n d*(volume l*volume r))).trans size
    have a := connected l v.1 hn hu h (fit _ List.mem_cons_self) fitL
    have g := ih v.2 j (fun u e => fit _ (List.mem_cons_of_mem _ e)) fitR
    simp only [Initial.Replay.GradeMeter.program,combine,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons]
    rw [Nat.succ_mul]
    exact Nat.add_le_add g a

theorem connected_parts (l : Axes hm) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (pos : 0 < d) (z : Decisions l) (q : Good n l)
    (enough : b * padded n d * volume l ≤ N) :
    ((subgroups n d b l).map (connectedFee hm n d N)).sum ≤ maxGrid M n d l.length N := by
  let u := d*ell n^2
  have hp : 0 < u := Nat.mul_pos pos (Nat.pow_pos (Population.ell_pos n))
  have h := BlockVariance.parts_flat hp l
  have v := connected_groups hn hu (BlockVariance.parts u l)
    (h.symm ▸ z) (h.symm ▸ q) (BlockVariance.parts_short hp l)
    (b:=b) (N:=N) (by rw [h];exact enough)
  refine v.trans (Nat.mul_le_mul_right _ ?_)
  have c := BlockVariance.parts_count hp l
  have r := Nat.le_mul_of_pos_right (BlockVariance.parts u l).length hp
  change _ ≤ l.length+2*u
  omega

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
