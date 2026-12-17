import ResidueFinishXLookup

/-! Wire interleaving, scans and the signed short transform fit the
same per-issue envelope, including for an empty list of factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims formIssue)
open Initial (radius)
open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded)
open SingleRun.Spare (reserved)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

def connectedFee (hm : 0 < M) (n d N : ℕ) (u : Summary) :=
  shortBill hm n d u + bridgeFee (shortInput M n N)
    (points n d (multiplicity n d u) u.dims.prod).size N u.dims.length

theorem connected (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (q : Good n l) (fit : l.length ≤ d*ell n^2)
    (enough : b * padded n d * volume l ≤ N) :
    connectedFee hm n d N (formIssue l n d b) ≤ shortLimit M n N := by
  have lim : l.length ≤ n^31 :=
    (ColumnX.few l hn hu fit).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have high := Initial.Replay.GradeMeter.capacity hn
  have width := Initial.width_bound hn
  have len : (formIssue l n d b).dims.length = l.length := List.length_map _
  have fee : bridgeFee (shortInput M n N) (points n d b (volume l)).size N l.length ≤
      partsPrice (shortInput M n N) (shortInput M n N) := by
    have le := point_count l enough
    apply bridgeFee_le <;> unfold shortInput <;> omega
  have pp : partsPrice (shortInput M n N) (shortInput M n N) ≤ envelope (shortInput M n N) :=
    Nat.le_add_right _ _
  unfold connectedFee
  rw [multiplicity_eq l q,len,show (formIssue l n d b).dims.prod = volume l from rfl]
  unfold shortBill
  split
  · rw [len]
    apply Nat.add_le_add _ (fee.trans pp)
    omega
  rw [multiplicity_eq l q,suffix_length,Nat.add_assoc,add_comm (shortFee ..)]
  have u : partsPrice (shortInput M n N) (shortInput M n N) +
      shortFee hm n b (ColumnX.suffix l n d) (factorize hm (formIssue l n d b).dims).1 ≤
        envelope (shortInput M n N) := by
    have size := (ColumnX.slots_size l hn fit b).trans enough
    apply (Nat.add_le_add_left (shortFee_le l a q _ (factorize_eq l q) _ _) _).trans
    have sm : (outerBook b (ColumnX.suffix l n d)
        (Layer.Layout.cellSchedule (radius n) l)).size ≤ shortInput M n N :=
      size.trans (Nat.le_add_left _ _)
    exact plus_setup (by unfold shortInput;omega) (Nat.zero_le _) (by unfold shortInput;omega)
      (Nat.zero_le _) (by unfold shortInput;omega) sm (by unfold shortInput;omega)
  have v := factorize_fee hm (formIssue l n d b).dims
  rw [len] at v
  exact Nat.add_le_add ((v.trans (Nat.mul_le_mul_right _ lim)).trans (Nat.le_add_left _ _))
    ((Nat.add_le_add_right fee _).trans u)
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
