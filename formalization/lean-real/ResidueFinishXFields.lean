import ResidueFinishXAll

/-! Column labels in passive, copy and Fourier order. An append of lists
of axes concatenates the two Fourier fields in mixed radix. -/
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


def flat (n d b v : ℕ) (f : Point n d b v → ℕ) : List ℕ := (points n d b v).entries.map f

def addr (r v x j k : ℕ) := x*(r*v) + (j*v+k)

theorem flat_at (f : Point n d b v → ℕ) (x : Point n d b v) :
    (flat n d b v f)[addr (reserved n d) v x.1 x.2.1 x.2.2]?.getD 0 = f x := by
  have e := ix_at (points n d b v) x
  have pe : ix (points n d b v) x = addr (reserved n d) v x.1 x.2.1 x.2.2 := by
    unfold points
    rw [ix_pair _ _ (List.nodup_finRange _) (Dense.distinct_pair _ _ (List.nodup_finRange _)
      (List.nodup_finRange _)), ix_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _),
      ix_finite,ix_finite,ix_finite,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]
    rfl
  rw [pe] at e
  simp only [flat,List.getElem?_map,e,Option.map_some,Option.getD_some]

theorem join_ix (l r : Axes hm) (q : Good n (l++r)) (x : coords l) (y : coords r) :
    ix (rows (l++r)) (PackedFourier.X.join l r x y) =
      ix (rows l) x * volume r + ix (rows r) y := by
  induction l with
  | nil =>
    have e : ix (rows ([] : Axes hm)) x = 0 := by
      apply ix_eq _ (List.nodup_singleton _) x 0
      cases x;rfl
    rw [e,zero_mul,zero_add]
    rfl
  | cons a l ih =>
    have j : Good n (l++r) := fun u e => q _ (List.mem_cons_of_mem _ e)
    have h : Good n l := fun u e => j _ (List.mem_append_left _ e)
    have nd := q.distinct a List.mem_cons_self
    change a.idx × coords l at x
    change ix (a.rows.pair (rows (l++r))) (x.1,PackedFourier.X.join l r x.2 y) =
      ix (a.rows.pair (rows l)) x * _ + _
    erw [ix_pair _ _ nd (ColumnX.row_nd _ j),ix_pair _ _ nd (ColumnX.row_nd _ h),
      ColumnX.row_count,ColumnX.row_count,ih j]
    simp only [volume,List.map_append,List.prod_append]
    ring

theorem merged (l r : Axes hm) (a : Decisions (l++r)) (q : Good n (l++r))
    (dl : Decisions l) (dr : Decisions r) (ql : Good n l) (qr : Good n r)
    (i : Fin (volume l)) (j : Fin (volume r)) :
    (ordered _ a q (Initial.Replay.merge l r ((ordered l dl ql).symm i)
      ((ordered r dr qr).symm j))).val = i.val*volume r+j.val := by
  have aux (s : Axes hm) (t : Decisions s) (h : Good n s) (x : coords s) :
      (ordered s t h x).val = ix (rows s) x := by
    let _ := t.coordEq
    exact rank_eq _ _
  rw [Initial.Replay.merge_eq,aux,join_ix l r q,← aux _ dl ql,← aux _ dr qr,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply]
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
