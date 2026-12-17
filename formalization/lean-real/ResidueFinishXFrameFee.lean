import ResidueFinishXFrame

/-! Full schedule scans on the two additional axes are charged explicitly.
One additional coordinate pair is enough for both passive copies. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial
open SmoothOrders (needed lengthAt Reserved)
variable {M w P h n H p d t : ℕ} {hm : 0 < M} {S : Type}

theorem bill_short {fs : Moves M S} {gs : StepList hm S P}
    (ok : Emits hm (h+t) fs gs) (rs : List S) {f : S → List ℕ}
    (hf : ∀ x, (f x).length = 2*d) (len : fs.length ≤ 3+6*d) :
    bill hm h w t d fs rs f ≤ price M w h t d rs.length P := by
  have c := (records_bound ok rs hf).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ len))
  have e := (ok.evaluate rs).2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ len)) _)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left c _)) e

def allotFee (hm : 0 < M) (h w t a b : ℕ) (xs : List (Part M)) :=
  bill hm h w t (xs.length+1) (replicated a b (full hm h w t xs))
    (outerBook a b (schedule hm h xs)).entries (tag (code hm h xs))

theorem allotFee_bound (h w t a b : ℕ) (xs : List (Part M)) (l : Axes hm)
    (u : Replay.Decisions l) (el : axes hm xs = l)
    {gs : StepList hm (SpareCopies.cells (h+1) l) P}
    (ok : Emits hm (h+t) (program h u ++ [normal M w t]) gs) :
    allotFee hm h w t a b xs ≤ price M w h t (l.length+1)
      (outerBook a b (Layer.Layout.cellSchedule h l)).size P := by
  subst l
  have e : Emits hm (h+t) (full hm h w t xs) gs := by
    rw [full,body_eq hm _ _ u]
    exact ok
  have len : (replicated a b (full hm h w t xs)).length ≤ 3 + 6*(xs.length+1) := by
    rw [replicated,List.length_map,List.length_map,full,List.length_append,body_eq hm _ _ u,
      program_length]
    simp only [axes,List.length_map,List.length_cons,List.length_nil]
    omega
  have elen : (axes hm xs).length = xs.length := List.length_map _
  rw [elen,← schedule_eq]
  refine bill_short (repeat_emits (repeat_emits e b) a) _ ?_ len
  intro z
  rw [tag,List.length_cons,List.length_cons,code_length,Nat.mul_succ]

variable {gs : SingleRun.Lists} {W : needed n gs → ℕ}
    (R : Reserved n H (lengthAt n gs) p M W)

def frameCharge (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) (n d t : ℕ) :=
  let f := parts hm hw dv
  let xs := copies f.out.1 t
  let b := radius n^(reserve n d - xs.length)
  f.out.2 + allotFee hm (radius n) w t (idle n d t) b xs

theorem frameCharge_bound (d t : ℕ) :
    frameCharge R.1 (pos_order R) (fit_order R).2.2 n d t ≤
      budget M (rootTransform R).n (radius n) t (t*(roots R).length+1)
        (frameRows R d t).size (Initial.width n) := by
  dsimp only [frameCharge]
  rw [suffix]
  have v := allotFee_bound _ _ _ (idle n d t) (suffixSize R d t) _ _
    (Replay.Decisions.copies (roots R) t) (replay_axes R t) (complete_emits R t)
  rw [PackedFourier.X.bundle_length] at v
  exact Nat.add_le_add (parts R.1 (pos_order R) (fit_order R).2.2).paid v

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
