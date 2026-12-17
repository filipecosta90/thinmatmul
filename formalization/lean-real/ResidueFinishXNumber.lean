import ResidueFinishXAddress

/-! Compute the actual slot ordinal without evaluating the factors.
The leading two fields are a passive ordinal and the unused portion
of the independent-copy number. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open SpareCopies
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims)
open Initial (radius reserve)
open Population (ell)
open Layer.Layout (cellSchedule)
open ColumnX (Good volume Address port layoutOf ordered padded)
variable {M n d b N : ℕ} {hm : 0 < M} {B : Type} {S : Type}

theorem rank_eq [DecidableEq S] (s : Schedule S) (y : S) :
    s.entries.idxOf y = ix s y := by
  unfold ix
  congr 2
  exact Subsingleton.elim _ _

def slotNumber (n d : ℕ) (ds : List ℕ) (i j k : ℕ) :=
  let h := radius n
  let v := h^ds.length
  (i*h^(reserve n d - ds.length)+j/v)*Initial.Replay.GradeMeter.space h ds +
    interleave h ds (j%v) k

variable (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n)
    (q : Good n l) (fit : l.length ≤ d*ell n^2) (e : B ≃ Fin b)
    (enough : b * padded n d * volume l ≤ N)

theorem number_eq (x : Address l B n d) :
    ((layoutOf l a hn fit enough).put (port l hn fit e x)).val =
      slotNumber n d (dims l) (e x.1).val x.2.1.val (ordered l a q x.2.2).val := by
  let _ := a.cellsEq (radius n+1)
  let _ := a.coordEq
  let c := ColumnX.suffix l n d
  let z := PackedFourier.X.stripe (Nat.two_pow_pos (12*ell n)) (ColumnX.room l hn fit) x.2.1
  let y := position (radius n+1) l (widen (radius n) _ z.2) x.2.2
  let cs := cellSchedule (radius n) l
  let ps := (Schedule.fin c).pair cs
  have nd := Initial.uniqueCells (radius n) l q.distinct
  change (ColumnX.slots l n d b).entries.idxOf (port l hn fit e x) = _
  rw [rank_eq]
  change ix ((Schedule.fin b).pair ps) (e x.1,z.1,y) = slotNumber _ _ _ _ _
    ((ColumnX.rows l).entries.idxOf x.2.2)
  have val : z.1.val = x.2.1.val/(radius n)^(dims l).length := by
    rw [dims,List.length_map,← SpareCopies.digits_eq];rfl
  let r : Fin ((radius n)^SpareCopies.digits l) :=
    ⟨x.2.1.val%(radius n)^SpareCopies.digits l,Nat.mod_lt _ (Nat.pow_pos (Nat.two_pow_pos _))⟩
  have rr : r.val = x.2.1.val%(radius n)^(dims l).length := by
    rw [dims,List.length_map,← SpareCopies.digits_eq]
  have yi : ix cs y = interleave (radius n) (dims l) r.val (ix (ColumnX.rows l) x.2.2) :=
    mixed (Nat.two_pow_pos _) l q r x.2.2
  rw [ix_pair _ _ (List.nodup_finRange _) (Dense.distinct_pair _ _ (List.nodup_finRange _) nd),
    ix_finite,rank_eq]
  dsimp only [ps,slotNumber]
  rw [ix_pair _ _ (List.nodup_finRange _) nd,ix_finite,yi,rr,val,
    Schedule.size_pair,Schedule.size_fin,Initial.Replay.GradeMeter.space_eq]
  have v : c = radius n^(reserve n d - (dims l).length) := by
    simp only [c,ColumnX.suffix,dims,List.length_map,SpareCopies.digits_eq]
  rw [v,show cs.size = Layer.space (radius n) l from Layer.Layout.cell_size ..]
  ring

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
