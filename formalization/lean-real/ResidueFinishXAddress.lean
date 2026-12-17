import ResidueFinishXPorts

/-! Unsigned arithmetic for the physical address of a transform port.
Split the independent-copy index in base h and the Fourier index in
its list of radices. Replace h by h+1 when interleaving. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open SpareCopies
open Initial.Replay.GradeMeter (dims unpair)
open Layer.Layout (cellSchedule)
open ColumnX (Good volume)
variable {M n h : ℕ} {hm : 0 < M} {S T : Type}

def interleave (h : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],_,_ => 0
  | a::ds, j, k =>
    let y := h^ds.length
    let v := ds.prod
    (j/y*a+k/v)*Initial.Replay.GradeMeter.space h ds + interleave h ds (j%y) (k%v)

noncomputable def ix (s : Schedule S) (x : S) := by
  classical
  exact s.entries.idxOf x

theorem ix_eq (s : Schedule S) (nd : s.entries.Nodup) (x : S) (k : ℕ)
    (e : s.entries[k]? = some x) : ix s x = k := by
  classical
  obtain ⟨h,hx⟩ := List.getElem?_eq_some_iff.mp e
  subst x
  exact List.get_idxOf nd ⟨k,h⟩

theorem ix_finite (x : Fin h) : ix (Schedule.fin h) x = x.val := by
  apply ix_eq _ (List.nodup_finRange _)
  change (List.finRange h)[x.val]? = _
  rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]
  exact congrArg some (Fin.ext rfl)

theorem ix_at (s : Schedule S) (x : S) : s.entries[ix s x]? = some x := by
  classical
  exact List.getElem?_idxOf (s.covers x)

theorem split_ix (s : Schedule S) (t : Schedule T)
    (a : s.entries.Nodup) (b : t.entries.Nodup) (x : S × T) :
    ix (s.pair t) x / t.size = ix s x.1 ∧ ix (s.pair t) x % t.size = ix t x.2 := by
  obtain ⟨u,v⟩ := unpair s t _ x (ix_at _ _)
  exact ⟨(ix_eq _ a _ _ u).symm,(ix_eq _ b _ _ v).symm⟩

theorem ix_pair (s : Schedule S) (t : Schedule T)
    (a : s.entries.Nodup) (b : t.entries.Nodup) (x : S × T) :
    ix (s.pair t) x = ix s x.1*t.size + ix t x.2 := by
  have z := split_ix s t a b x
  rw [← z.1,← z.2,Nat.div_add_mod']

theorem ordinary (l : Axes hm) : (dims l).prod = volume l := rfl

theorem mixed (hp : 0<h) (l : Axes hm) (q : Good n l) (r : Fin (h^SpareCopies.digits l))
    (x : coords l) :
    ix (cellSchedule h l)
      (position (h+1) l (widen h _ (PackedFourier.X.put hp _ r)) x) =
      interleave h (dims l) r.val (ix (ColumnX.rows l) x) := by
  induction l with
  | nil =>
    apply ix_eq _ (List.nodup_singleton _) _ 0; rfl
  | cons a l ih =>
    have rest : Good n l := fun i hi => q i (List.mem_cons_of_mem _ hi)
    have nd := q.distinct a List.mem_cons_self
    let z := Fin.cast (show h^(SpareCopies.digits l + 1) = h*h^(SpareCopies.digits l)
      from Nat.pow_succ') r
    let i := Copies.major (Nat.pow_pos hp) z
    let j := Copies.minor (Nat.pow_pos hp) z
    have eq := split_ix a.rows (ColumnX.rows l) nd (ColumnX.row_nd l rest) x
    rw [ColumnX.row_count] at eq
    let y := position (h+1) l (widen h _ (PackedFourier.X.put hp _ j)) x.2
    change ix (((Schedule.fin (h+1)).pair a.rows).pair (cellSchedule h l))
      ((i.castSucc,x.1),y) =
      interleave h (a.rows.size :: dims l) r.val (ix (a.rows.pair (ColumnX.rows l)) x)
    have hi : i.val = r.val/h^(dims l).length := by
      rw [dims,List.length_map,← SpareCopies.digits_eq];rfl
    have hj : j.val = r.val%h^(dims l).length := by
      rw [dims,List.length_map,← SpareCopies.digits_eq];rfl
    have yi : ix (cellSchedule h l) y =
        interleave h (dims l) j.val (ix (ColumnX.rows l) x.2) := ih rest j x.2
    rw [ix_pair _ _ (Dense.distinct_pair _ _ (List.nodup_finRange _) nd)
      (Initial.uniqueCells _ _ rest.distinct),interleave]
    dsimp only
    rw [ix_pair _ _ (List.nodup_finRange _) nd,ix_finite,Fin.val_castSucc,hi,yi,hj,
      ordinary,Layer.Layout.cell_size,Initial.Replay.GradeMeter.space_eq]
    erw [eq.1,eq.2]
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
