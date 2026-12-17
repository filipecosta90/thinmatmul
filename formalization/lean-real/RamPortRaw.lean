import RamPortDeliver
import RegStage
import StraightSourceDebitSize

namespace ThinMatmul.WordRAM.Flat.Registers.Wiring
open Transpose GroupedRect BatchBuilder
open GroupedRect.Combine GroupedCopies IntegralList
open BudgetTransfer (streamSize NamedRaw)
set_option maxHeartbeats 640000
variable {I O A : Type} {a w z d x y k r e u v t f b n : ℕ}
local instance : DecidableEq (Target d x y k).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

def digitPrice (b : ℕ) := 80*(b+1)*(b+10)+4

def prefixPrice (b : ℕ) := 4+(b+b*(b*b))*(digitPrice b+32)

def stagePrice (b : ℕ) := prefixPrice b + b*(b*b)*(52*(b*(b*b))+128)+16

variable [Lean.Grind.CommRing A] {M : ListForm A (Target d x y k) r e}
    (D : Copies.Coordinates ℤ A a) (P : Batch M u v)

omit [Lean.Grind.CommRing A] in
theorem small (N : Network A I O) (h : N.inputs.size + N.gates.length ≤ b+b*(b*b)) :
    Table.ticks N (digitPrice b) ≤ prefixPrice b := by
  unfold Table.ticks prefixPrice
  rw [add_assoc,←add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem trans_small (raw : streamSize P ≤ b) (hd : d ≤ b) (hx : x ≤ b) (hk : k ≤ b) :
    Table.ticks P.decode.transpose (digitPrice b) ≤ prefixPrice b := by
  have h : P.decode.outputs.size ≤ Fintype.card (Combine.Block d x k) := by
    classical
    rw [Schedule.size,←List.toFinset_card_of_nodup P.decode.outDistinct]
    exact Finset.card_le_univ _
  simp only [Combine.Block,Fintype.card_prod,Fintype.card_fin] at h
  have lt : P.decode.outputs.size ≤ b*(b*b) := h.trans (Nat.mul_le_mul hd (Nat.mul_le_mul hx hk))
  apply small
  simp only [Network.transpose,List.length_map,List.length_reverse]
  unfold streamSize at raw
  omega

def named (names : NamedRaw b t P) (ht : 2304*t ≤ b)
    (raw : streamSize P ≤ b) (hd : d ≤ b) (hx : x ≤ b) (hk : k ≤ b)
    (ha : a ≤ b) (hr : r ≤ b) :
    Wiring (BatchBuilder.project D P) (stagePrice b) where
  first := by
    have h := raw
    unfold streamSize at h
    let label := names.left.extend (s:=b+10) (by omega)
    let T := Table.prepared D P.first label
    exact (Wired.slab T
      ((FiniteFormula.grid u v).pair (Combine.keys d x y (e*a)))
      (Dense.distinct_pair _ _ FiniteFormula.grid_nd keys_nd)
      (fun i => P.first.output (i.1,(access D i.2).1)) (fun i => (access D i.2).2)).widen
        ((small P.first (b:=b) (by omega)).trans (by unfold stagePrice;omega))
  right := by
    have h := raw
    unfold streamSize at h
    let label := names.right.extend (s:=b+10) (by omega)
    let T := Table.prepared D P.right label
    exact (Wired.slab T (Schedule.fin (r*(a*a))) (List.nodup_finRange _)
      (fun i => P.right.output (BatchBuilder.source D i)) (digitR D)).widen
        ((small P.right (b:=b) (by omega)).trans (by unfold stagePrice;omega))
  decode := by
    let label := names.out.extend (s:=b+10) (by omega)
    let V := Table.prepared D P.decode.transpose label
    let C := Selectors.beginAt V (fun i => P.decode.transpose.output (BatchBuilder.source D i))
    let U := Selectors.emit (Cells.weights D (multiplier D) (coeff D M))
      (List.finRange (r*(a*a))) C
    exact U.adjoint.widen (by
      change Table.ticks P.decode.transpose (digitPrice b) +
        (List.finRange (r*(a*a))).length*(52*(r*(a*a))+128)+16 ≤ stagePrice b
      rw [List.length_finRange]
      unfold stagePrice
      have a' := Nat.mul_le_mul hr (Nat.mul_le_mul ha ha)
      exact Nat.add_le_add_right (Nat.add_le_add (trans_small P raw hd hx hk)
        (Nat.mul_le_mul a' (Nat.add_le_add_right (Nat.mul_le_mul_left 52 a') _))) _)

end ThinMatmul.WordRAM.Flat.Registers.Wiring
