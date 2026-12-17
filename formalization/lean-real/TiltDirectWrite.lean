import TiltDirectMatrix

/-! A direct walk over the ordered coefficient vectors. The recurrence
evaluates each shorter list once. Copy charges include a visit even to
a zero-length block, and the last append is charged separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Direct
open Lean.Grind Transpose GroupedRect
open BoundedBank (Allowed)
open RawPort.Vector Cascade.Compile
variable {T : Type} {a b t u v P w : ℕ}

def copyCharge (n : ℕ) (xs : List T) := (n+1)*((xs.length+1)*12)

def stageCost (P : ℕ) :=
  (2+P*unitCost P) + (P+1)*((P+1)*12) + (P+1)*((P+1)*12) + (P+1)*8 + 16

theorem stage_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun i => stageCost (f i)) := by
  let c := Poly.constant
  let s := h.add (c 1)
  let r := s.mul (s.mul (c 12))
  exact (((((c 2).add (h.mul (((h.add h).add (c 4)).power 2))).add r).add r).add (s.mul (c 8))).add (c 16)

def write (a b : ℕ) (xs : List T) : ℕ → List T × ℕ
  | 0 => ([],2)
  | 1 => (xs,2)
  | t+2 =>
    let p := write a b xs (t+1)
    let z := radixPow b (t+1)
    let l := copies a p.1
    let fee := z.cost + copyCharge a p.1 + copyCharge z.val xs + (l.length+1)*8 + 16
    (l ++ copies z.val xs,p.2 + fee)

theorem write_eq (a b : ℕ) (xs : List T) (t : ℕ) :
    (write a b xs t).1 = powered a b xs t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases t with
    | zero => rfl
    | succ t => simp only [write,Scale.exact,ih,powered]

theorem earlier (a b : ℕ) (xs : List T) (t : ℕ) (ha : 0 < a) :
    (powered a b xs t).length ≤ (powered a b xs (t+1)).length := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t =>
    conv_rhs => rw [powered,List.length_append,count_copies]
    exact le_trans (Nat.le_mul_of_pos_left _ ha) (Nat.le_add_right ..)

theorem rows_le (xs : List T) (ha : 0 < a) (ht : 0 < t)
    (h : (powered a b xs t).length ≤ P) : xs.length ≤ P := by
  have mono : Monotone (fun r => (powered a b xs r).length) :=
    monotone_nat_of_le_succ (fun i => earlier a b xs i ha)
  exact (mono (show 1 ≤ t from ht)).trans h

theorem copy_le {n : ℕ} {xs : List T} (h : n ≤ P) (e : xs.length ≤ P) :
    copyCharge n xs ≤ (P+1)*((P+1)*12) :=
  Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.mul_le_mul_right _ (Nat.succ_le_succ e))

theorem write_le (xs : List T) (ha : 0 < a) (hb : 0 < b) (sa : a ≤ P) (st : t ≤ P)
    (sb : b^t ≤ P) (last : (powered a b xs t).length ≤ P) :
    (write a b xs t).2 ≤ 2+t*stageCost P := by
  induction t with
  | zero => simp [write]
  | succ t ih =>
    cases t with
    | zero => exact Nat.le_add_right .. 
    | succ t =>
      have prev := (earlier _ _ _ (t+1) ha).trans last
      have start := rows_le xs ha (Nat.succ_pos _) prev
      have sp := (Nat.pow_le_pow_right hb (Nat.le_succ _)).trans sb
      have first : (copies a (powered a b xs (t+1))).length ≤ P := by
        rw [powered,List.length_append] at last
        exact le_trans (Nat.le_add_right ..) last
      have rx := radixPow_small hb ((Nat.le_self_pow (Nat.succ_ne_zero _) b).trans sp) sp
      have cap := rx.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans st)) 2)
      rw [Nat.succ_mul (t+1), ← add_assoc 2, write]
      dsimp only
      refine Nat.add_le_add (ih (by omega) sp prev) ?_
      rw [Scale.exact,write_eq]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add cap (copy_le sa prev)) (copy_le sp start))
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ first))) le_rfl

end ThinMatmul.BudgetTransfer.Flat.Direct
