import MeshChoose
import MeshVisits

/-! Charge each of the bounded lists examined, including rejected
records. Every successful parse additionally pays for compilation,
the size comparison and all register and tape accesses. -/
set_option exponentiation.threshold 1024
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

structure ParserCharge where
  amount : ℕ → ℕ → ℕ → ℕ → List Token → ℕ
  degree : ℕ
  bound : ∀ {M a b c l}, l ∈ records (window M) → a ≤ M → b ≤ M → c ≤ M →
    amount M a b c l ≤ (M+2)^degree

def price (T : Tariff) (p : Recipe a b c) :=
  p.fee T + p.run.P.work

def checkFee (P : ParserCharge) (M a b c : ℕ) (l : List Token) :=
  P.amount M a b c l + (window M+2)^8

def charge (P : ParserCharge) (T : Tariff) (a b c : ℕ) :=
  let M := cutoff a b c
  (((records (window M)).map (checkFee P M a b c)).sum +
    ((menu a b c).map (price T)).sum) + (Built.direct a b c).record 0

theorem records_short (M : ℕ) : (records (window M)).length ≤ (M+2)^270 := by
  have h : window M+2 ≤ (M+2)^3 := by
    unfold window
    rw [pow_succ _ 2]
    have e : 2 ≤ (M+2)^2 := le_trans (by decide : 2 ≤ (2:ℕ)^2)
      (Nat.pow_le_pow_left (by omega) _)
    nlinarith
  exact (records_bound _).trans ((Nat.pow_le_pow_left h 90).trans_eq (pow_mul ..).symm)

theorem sum_by_length {α : Type*} (l : List α) (f : α → ℕ) {z : ℕ}
    (v : ∀ t ∈ l, f t ≤ z) : (l.map f).sum ≤ l.length*z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,mul_comm l.length,add_comm]
    rw [mul_comm z]
    exact Nat.add_le_add (ih (fun x h => v x (List.mem_cons_of_mem _ h))) (v a List.mem_cons_self)

theorem combine_cost {x y u v : ℕ} (h : x ≤ (M+2)^u) (k : y ≤ (M+2)^v) :
    x+y ≤ (M+2)^(u+v+1) := by
  have hx := h.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right u v))
  have hy := k.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left v u))
  rw [pow_succ]
  nlinarith

theorem check_total (P : ParserCharge) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) :
    ((records (window M)).map (checkFee P M a b c)).sum ≤ (M+2)^(270+(P.degree+24+1)) := by
  rw [pow_add]
  refine le_trans (sum_by_length _ _ ?_) (Nat.mul_le_mul (records_short M) le_rfl)
  intro t ht
  have cap : window M+2 ≤ (M+2)^3 := by
    unfold window
    rw [pow_succ _ 2]
    have e : 2 ≤ (M+2)^2 := le_trans (by decide : 2 ≤ (2:ℕ)^2)
      (Nat.pow_le_pow_left (by omega) _)
    nlinarith
  exact combine_cost (P.bound ht ha hb hc)
    ((Nat.pow_le_pow_left cap 8).trans_eq (pow_mul ..).symm)

def menuDegree (T : Tariff) := 270+(feeDegree T.degree+66000110+1)

theorem menu_total (T : Tariff) (a b c : ℕ) :
    ((menu a b c).map (price T)).sum ≤ (cutoff a b c+2)^menuDegree T := by
  have cap : (menu a b c).length ≤ (cutoff a b c+2)^270 :=
    (List.length_filterMap_le ..).trans (records_short _)
  rw [menuDegree,pow_add]
  refine le_trans (sum_by_length _ _ ?_) (Nat.mul_le_mul cap le_rfl)
  intro p h
  have e := menu_sound h
  exact combine_cost (Script.fee_eleven T p e.2 e.1) (Script.work_eleven p e.2 e.1)

end ThinMatmul.Aspect.Mesh
