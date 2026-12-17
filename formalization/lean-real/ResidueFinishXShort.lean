import ResidueFinishXScan

/-! The same ordinal procedure without the normalization wire compiles
each short column. Its complete input consists of integer dimensions
and the corresponding form of the grade computation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial (radius reserve width)
open Initial.Replay (duplicate Decisions)
open Initial.Replay.GradeMeter (dims form formIssue)
open ColumnX (Good stageOf slots)
open Population (ell)
open Layer.Layout (cellSchedule)
variable {M n d b P : ℕ} {hm : 0 < M}

def suffixLength (n d : ℕ) (v : Initial.Replay.GradeMeter.Form) := radius n ^ (reserve n d - v.dims.length)

def multiplicity (n d : ℕ) (v : Initial.Replay.GradeMeter.Form) :=
  v.occupied / (suffixLength n d v * Initial.Replay.GradeMeter.space (radius n) v.dims)

theorem suffix_length (l : Axes hm) (n d b : ℕ) :
    suffixLength n d (formIssue l n d b) = ColumnX.suffix l n d := by
  simp only [suffixLength,formIssue,form,dims,List.length_map,ColumnX.suffix,SpareCopies.digits_eq]

private theorem volume_pos (l : Axes hm) (q : Good n l) : 0 < ColumnX.volume l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons a l ih =>
    obtain ⟨p,_,rfl⟩ := q a List.mem_cons_self
    apply Nat.mul_pos _ (ih fun x h => q _ (List.mem_cons_of_mem _ h))
    change 0 < (Schedule.fin p.size).size
    rw [Schedule.size_fin]
    exact (digit hm p).pos

theorem multiplicity_eq (l : Axes hm) (q : Good n l) (d b : ℕ) :
    multiplicity n d (formIssue l n d b) = b := by
  rw [multiplicity,suffix_length]
  simp only [formIssue,form]
  apply Nat.mul_div_cancel
  rw [Initial.Replay.GradeMeter.space_eq,ColumnX.space]
  exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
    (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (volume_pos l q))

def shortCore (hm : 0 < M) (n b r : ℕ) (xs : List (Part M)) :=
  print hm (radius n) (replicated b r (body hm (radius n) xs))
    (outerBook b r (schedule hm (radius n) xs)).entries (tag (code hm (radius n) xs))

def short (hm : 0 < M) (n d : ℕ) (v : Initial.Replay.GradeMeter.Form) :=
  shortCore hm n (multiplicity n d v) (suffixLength n d v) (factorize hm v.dims).1

theorem shortCore_eq (l : Axes hm) (a : Decisions l) (q : Good n l)
    (xs : List (Part M)) (eq : axes hm xs = l) (b r : ℕ) :
    let _inst := a.cellsEq (radius n+1)
    shortCore hm n b r xs =
      oracle (duplicate b (duplicate r (stageOf l a q))).fs
        (outerBook b r (cellSchedule (radius n) l)).entries := by
  subst l
  let _inst := a.cellsEq (radius n+1)
  have e : Emits hm (radius n) (body hm (radius n) xs) (stageOf _ a q).fs := by
    rw [body_eq hm _ _ a]
    exact columns_emit _ a q
  have v := repeat_emits (repeat_emits e r) b
  rw [shortCore,replicated,print_eq v _ (tag_inj (code_injective hm _ xs)),schedule_eq]
  rfl

theorem short_eq (l : Axes hm) (a : Decisions l) (q : Good n l) (b d : ℕ) :
    let _inst := a.cellsEq (radius n+1)
    short hm n d (formIssue l n d b) =
      oracle (duplicate b (duplicate (ColumnX.suffix l n d) (stageOf l a q))).fs
        (ColumnX.slots l n d b).entries := by
  rw [short,multiplicity_eq l q,suffix_length]
  exact shortCore_eq l a q _ (factorize_eq l q) _ _

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
