import ResidueFinishXDuplicate

/-! The frame's source ordinal equals the actual array index used in
Replay.task, including the repeated passive slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial
open Population (ell)
open SmoothOrders (needed lengthAt Reserved)
open BudgetTransfer.AlgebraDots (coordinates)
variable {M w n H p d t : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
    (R : Reserved n H (lengthAt n gs) p M W)

def outer (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) (n d t : ℕ) :=
  let xs := copies (parts hm hw dv).out.1 t
  let b := radius n^(reserve n d - xs.length)
  allot hm (radius n) w t (idle n d t) b xs

theorem suffix (d t : ℕ) :
    radius n^(reserve n d -
      (copies (parts R.1 (pos_order R) (fit_order R).2.2).out.1 t).length) =
    suffixSize R d t := by
  rw [suffixSize,SpareCopies.digits_eq,← replay_axes R t]
  simp only [axes,List.length_map]

theorem outer_eq (d t : ℕ) :
    let _inst : DecidableEq (SpareCopies.cells (radius n+1) (rows R t)) :=
      (Replay.Decisions.copies (roots R) t).cellsEq _
    outer R.1 (pos_order R) (fit_order R).2.2 n d t =
      oracle (Replay.duplicate (idle n d t)
        (Replay.duplicate (suffixSize R d t) (Replay.one R t))).fs
        (frameRows R d t).entries := by
  let _inst : DecidableEq (SpareCopies.cells (radius n+1) (rows R t)) :=
    (Replay.Decisions.copies (roots R) t).cellsEq _
  dsimp only [outer]
  rw [suffix]
  exact allot_eq _ _ _ _ _ _ (rows R t) (Replay.Decisions.copies (roots R) t) (replay_axes R t)
    (complete_emits R t)

theorem frame_exact (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d) :
    let actual := (Replay.duplicate (idle n d t)
      (Replay.duplicate (suffixSize R d t) (Replay.one R t))).fs
    let rs := (frameRows R d t).entries
    outer R.1 (pos_order R) (fit_order R).2.2 n d t =
      ((IntegralLayers.cleared actual).map (fun g => rs.map fun z => (edges (g z)).length),
        (expected actual rs).map fun u =>
          (((Replay.frame R fit ht).put u.1).val,coordinates (tower M).D u.2)) :=
  outer_eq R d t

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
