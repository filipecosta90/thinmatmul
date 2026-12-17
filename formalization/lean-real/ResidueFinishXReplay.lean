import ResidueFinishXCharge

/-! A complete replay packet from integer orders. No input vector,
matrix entry, prime factorization, axis equality function or schedule
is supplied to materialize. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial
open SmoothOrders (needed lengthAt Reserved)
open Layer.Layout (cellSchedule)
variable {M w P : ℕ} {hm : 0 < M}

def packFee (hm : 0 < M) (h w t : ℕ) (xs : List (Part M)) :=
  bill hm h w t xs.length (full hm h w t xs) (schedule hm h xs).entries (code hm h xs)

theorem packFee_bound (h w t : ℕ) (xs : List (Part M)) (l : Axes hm)
    (u : Replay.Decisions l) (el : axes hm xs = l)
    {gs : StepList hm (SpareCopies.cells (h+1) l) P}
    (ok : Emits hm (h+t) (program h u ++ [normal M w t]) gs) :
    packFee hm h w t xs ≤ price M w h t l.length (cellSchedule h l).size P := by
  subst l
  have e : Emits hm (h+t) (full hm h w t xs) gs := by
    rw [full,body_eq hm _ _ u]
    exact ok
  have len : (full hm h w t xs).length = 3 + 6*xs.length := by
    rw [full,List.length_append,body_eq hm _ _ u,program_length]
    simp only [axes,List.length_map,List.length_cons,List.length_nil]
    omega
  have v := bill_bound (w:=w) e (schedule hm h xs).entries (code_length hm h xs) len
  have a : (axes hm xs).length = xs.length := List.length_map _
  rw [a,← schedule_eq]
  exact v

def materialize (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) (h t : ℕ) :=
  let f := parts hm hw dv
  pack hm h w t (copies f.out.1 t)

def charge (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) (h t : ℕ) :=
  let f := parts hm hw dv
  f.out.2 + packFee hm h w t (copies f.out.1 t)

def budget (M w h t d N P : ℕ) := partsPrice M w + price M w h t d N P

variable {n H p : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
    (R : Reserved n H (lengthAt n gs) p M W)

theorem replay_axes (t : ℕ) :
    axes R.1 (copies (parts R.1 (pos_order R) (fit_order R).2.2).out.1 t) = rows R t := by
  rw [(parts R.1 (pos_order R) (fit_order R).2.2).ok,axes_copies]
  rfl

theorem materialize_eq (t : ℕ) :
    let _inst : DecidableEq (SpareCopies.cells (radius n+1) (rows R t)) := (Replay.Decisions.copies (roots R) t).cellsEq _
    materialize R.1 (pos_order R) (fit_order R).2.2 (radius n) t =
      oracle (Replay.one R t).fs (cellSchedule (radius n) (rows R t)).entries := by
  let _inst : DecidableEq (SpareCopies.cells (radius n+1) (rows R t)) := (Replay.Decisions.copies (roots R) t).cellsEq _
  exact pack_eq _ _ _ _ (rows R t) (Replay.Decisions.copies (roots R) t) (replay_axes R t)
    (complete_emits R t)

theorem charge_bound (t : ℕ) :
    charge R.1 (pos_order R) (fit_order R).2.2 (radius n) t ≤
      budget M (rootTransform R).n (radius n) t (t*(roots R).length)
        ((radius n+1)^(t*(roots R).length)*(rootTransform R).n^t) (Initial.width n) := by
  have v := packFee_bound _ _ _ _ _ (Replay.Decisions.copies (roots R) t) (replay_axes R t)
    (complete_emits R t)
  rw [PackedFourier.X.bundle_length,PackedFourier.X.size_bundle,← order R] at v
  exact Nat.add_le_add (parts R.1 (pos_order R) (fit_order R).2.2).paid v

theorem slots {d t : ℕ} (fit : t*(n+1) ≤ d*Population.ell n^2) (ht : t ≤ 2*d) :
    (radius n+1)^(t*(roots R).length)*(rootTransform R).n^t ≤ countSlots n d := by
  have b := frame_size R fit ht
  simp only [frameRows,Parallel.copies,Schedule.size_pair,Schedule.size_fin,rows,
    PackedFourier.X.size_bundle,← order R] at b
  have a : 0 < idle n d t := Nat.pow_pos (lt_of_lt_of_le (pos_order R) (fit_order R).2.1)
  have c : 0 < suffixSize R d t := Nat.pow_pos (Nat.two_pow_pos _)
  exact (Nat.le_mul_of_pos_left _ c).trans ((Nat.le_mul_of_pos_left _ a).trans b)

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
