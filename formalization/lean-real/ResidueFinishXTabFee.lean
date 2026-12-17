import ResidueFinishXPlot

/-! Charge up to twelve full table sweeps per branch to build both
subtables and read the arrays back at each endpoint. Reserve a further
U² units for suffix multiplication. Include the quadratic
arithmetic for each interleaving in the source table. The setup
allowance for a root order is free in a short-column issue, which
recovers its digit factors directly from the form. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.Flat.Sweep.Trial BudgetTransfer.Flat Cascade.Compile

def tableFee (U Z N c : ℕ) :=
  (2*N*Z + Z*(c+1)^2 + 12*N*(N+24) + U^2)*unitCost U

theorem tableFee_le {U Z N c : ℕ} (large : 513 ≤ U) (hz : Z ≤ U) (hn : N ≤ U) (hc : c+1 ≤ U) :
    tableFee U Z N c ≤ partsPrice U U := by
  have t : 2*N*Z + Z*(c+1)^2 + 12*N*(N+24) + U^2 ≤ 2*U*U + U*U^2 + 12*U*(U+24) + U^2 := by gcongr
  have le : 2*U*U + U*U^2 + 12*U*(U+24) + U^2 ≤ (U+1)*(U*(U+U) + U*(U+U)) := by
    nlinarith [Nat.mul_le_mul_right (U^2) large,Nat.mul_le_mul_right U large]
  have cost : (U+U)*unitCost U ≤ powFee U + divCost U + 2 + 4 := by
    unfold powFee divCost
    rw [Nat.add_mul,Nat.succ_mul]
    have a := Nat.mul_le_mul_left U (Nat.le_add_right (unitCost U) 2)
    omega
  have pay : U*(U+U)*unitCost U ≤ Digits.orderFee U := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left U cost).trans (Nat.le_add_right _ _)
  apply (Nat.mul_le_mul_right _ (t.trans le)).trans
  rw [Nat.mul_assoc (U+1),Nat.add_mul (U*(U+U))]
  exact (Nat.mul_le_mul_left (U+1) ((Nat.add_le_add pay pay).trans
    (Nat.le_add_right _ 3))).trans (Nat.le_add_left _ _)

open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims formIssue)

open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded)
open SingleRun.Spare (reserved)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

def routedFee (hm : 0 < M) (n d N : ℕ) (u : Summary) :=
  shortBill hm n d u + tableFee (shortInput M n N)
    (points n d (multiplicity n d u) u.dims.prod).size N u.dims.length

theorem routed (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (q : Good n l) (fit : l.length ≤ d*ell n^2)
    (enough : b * padded n d * volume l ≤ N) :
    routedFee hm n d N (formIssue l n d b) ≤ shortLimit M n N := by
  have lim : l.length ≤ n^31 :=
    (ColumnX.few l hn hu fit).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have high := Initial.Replay.GradeMeter.capacity hn
  have width := Initial.width_bound hn
  have len : (formIssue l n d b).dims.length = l.length := List.length_map _
  have fee : tableFee (shortInput M n N) (points n d b (volume l)).size N l.length ≤
      partsPrice (shortInput M n N) (shortInput M n N) := by
    have le := point_count l enough
    have big : 513 ≤ n^31 := hn.trans (Nat.le_self_pow (by decide) n)
    apply tableFee_le <;> unfold shortInput <;> omega
  have pp : partsPrice (shortInput M n N) (shortInput M n N) ≤ envelope (shortInput M n N) :=
    Nat.le_add_right _ _
  unfold routedFee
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
        (Layer.Layout.cellSchedule (Initial.radius n) l)).size ≤ shortInput M n N :=
      size.trans (Nat.le_add_left _ _)
    exact plus_setup (by unfold shortInput;omega) (Nat.zero_le _) (by unfold shortInput;omega)
      (Nat.zero_le _) (by unfold shortInput;omega) sm (by unfold shortInput;omega)
  have v := factorize_fee hm (formIssue l n d b).dims
  rw [len] at v
  exact Nat.add_le_add ((v.trans (Nat.mul_le_mul_right _ lim)).trans (Nat.le_add_left _ _))
    ((Nat.add_le_add_right fee _).trans u)
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
