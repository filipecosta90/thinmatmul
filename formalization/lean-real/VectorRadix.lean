import VectorTables

/-! Recursive power computation plus mixed-radix indexing. Arithmetic at
inputs below b+1 receives an allowance quadratic in b+1, even for
division and remainder. Each split and join here reconstructs its own
radix, without an oracle for intermediate powers. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 300000
namespace ThinMatmul.RawPort.Vector
open PowerDigits StoppedList GroupedRect
variable {m t i r a b c k : ℕ}

structure Scale (n i : ℕ) where
  val : ℕ
  cost : ℕ
  exact : val = n^i

def radixPow (n : ℕ) : (i : ℕ) → Scale n i
  | 0 => ⟨1,2,by simp⟩
  | i+1 =>
    let x := radixPow n i
    ⟨n*x.val,x.cost+(x.val+n+4)^2,by rw [x.exact,pow_succ']⟩

def unitCost (m : ℕ) := (m+m+4)^2

theorem radixPow_small (p : 0 < r) (h : r ≤ m) (hi : r^i ≤ m) :
    (radixPow r i).cost ≤ 2+i*unitCost m := by
  induction i with
  | zero => simp [radixPow]
  | succ i ih =>
    have e := (Nat.pow_le_pow_right p (Nat.le_succ i)).trans hi
    simp only [radixPow,Scale.exact,Nat.succ_mul,← add_assoc]
    exact Nat.add_le_add (ih e) (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add e h) 4) 2)

def oneCost (m : ℕ) := 2 + m*unitCost m + 3*unitCost m + 16

structure Guard (m t r : ℕ) : Prop where
  pos : 0 < r
  count : t ≤ m
  size : r^t ≤ m
  base : r ≤ m

namespace Guard
variable (h : Guard m t r)
include h
theorem powers (e : i ≤ t) : r^i ≤ m :=
  (Nat.pow_le_pow_right h.pos e).trans h.size

theorem cost (e : i ≤ t) :
    (radixPow r i).cost + 3*unitCost m + 16 ≤ oneCost m :=
  Nat.add_le_add_right (Nat.add_le_add_right ((radixPow_small h.pos h.base (h.powers e)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (e.trans h.count)) _)) _) _

theorem measured (e : i+1 ≤ t) :
    (radixPow r i).cost + 3*unitCost (r*(radixPow r i).val) + 16 ≤ oneCost m := by
  refine le_trans ?_ (h.cost (Nat.le_of_succ_le e))
  have le : r * (radixPow r i).val ≤ m := by
    rw [Scale.exact,← Nat.pow_succ']
    exact h.powers e
  unfold unitCost
  gcongr

def part (e : i+1 ≤ t) : Read ((wire r).split i) (oneCost m) where
  run w :=
    let x := radixPow r i
    let z : Fin (r*r^i) := Fin.cast Nat.pow_succ' w
    let h₁ : z.val / x.val < r := by rw [x.exact];exact (Copies.major (Nat.pow_pos h.pos) z).isLt
    let h₂ : z.val % x.val < r^i := by rw [x.exact];exact Nat.mod_lt _ (Nat.pow_pos h.pos)
    ((⟨z.val/x.val,h₁⟩,⟨z.val%x.val,h₂⟩),x.cost + 3*unitCost (r*x.val) + 16)
  ok w := by
    apply Prod.ext <;> apply Fin.ext <;> simp only [Scale.exact] <;> rfl
  fee _ := h.measured e

def merge (e : i+1 ≤ t) :
    Read (fun y : Fin r × Fin (r^i) => (wire r).join i y.1 y.2) (oneCost m) where
  run w :=
    let x := radixPow r i
    let valid : w.1.val*x.val+w.2.val < r^(i+1) := by
      rw [x.exact,pow_succ']
      exact (Copies.combine w.1 w.2).isLt
    (⟨w.1.val*x.val+w.2.val,valid⟩,x.cost + 3*unitCost (r*x.val) + 16)
  ok w := by apply Fin.ext; simp only [Scale.exact]; rfl
  fee _ := h.measured e

def enumerate (e : i ≤ t) : Written ((wire r).items i) (oneCost m) where
  out := let x := radixPow r i; (List.finRange x.val).map (Fin.cast x.exact)
  cost := let x := radixPow r i; x.cost + (x.val+1)*16
  ok := by
    apply List.ext_getElem
    · simp [wire,Schedule.fin,Scale.exact]
    · intro i h₁ h₂
      apply Fin.ext
      simp [wire,Schedule.fin]
  paid := by
    change (radixPow r i).cost + ((radixPow r i).val+1)*16 ≤ ((Schedule.fin (r^i)).size+1)*oneCost m
    rw [Schedule.size_fin,Scale.exact,oneCost,mul_add _ _ 16]
    have f := h.cost e
    unfold oneCost at f
    exact Nat.add_le_add ((show (radixPow r i).cost ≤ 2+m*unitCost m + 3*unitCost m by omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) le_rfl
  pos := by
    change 0 < (Schedule.fin (r^i)).size
    rw [Schedule.size_fin]
    exact Nat.pow_pos h.pos

end Guard

def digits (m : ℕ) := 3*oneCost m + 128

structure AxisCode {A : Type} {X : ℕ → Type} (axis : Axis A X) (n limit : ℕ) where
  base : Written axis.base limit
  items : ∀ i, i ≤ n → Written (axis.items i) limit
  split : ∀ i, i+1 ≤ n → Read (axis.split i) limit
  join : ∀ i, i+1 ≤ n →
    Read (fun v : A × X i => axis.join i v.1 v.2) limit

private theorem lo (m : ℕ) : 8 ≤ digits m := by unfold digits;omega
private theorem high (m : ℕ) : oneCost m ≤ digits m := by unfold digits;omega

def single (h : Guard m t r) : AxisCode (wire r) t (digits m) where
  base := (Written.ord r h.pos).widen (lo m)
  items _i e := (h.enumerate e).widen (high m)
  split _i e := (h.part e).widen (high m)
  join _i e := (h.merge e).widen (high m)

def triple (x : Guard m t a) (y : Guard m t b) (z : Guard m t c) :
    AxisCode (block a b c) t (digits m) where
  base := (Written.three a b c x.pos y.pos z.pos).widen (by unfold digits;omega)
  items i e :=
    let s := (x.enumerate e).product ((y.enumerate e).product (z.enumerate e))
    s.widen (by unfold digits;omega)
  split i e := {
    run w :=
      let u := (x.part e).run w.1
      let v := (y.part e).run w.2.1
      let l := (z.part e).run w.2.2
      (((u.1.1,v.1.1,l.1.1),(u.1.2,v.1.2,l.1.2)),u.2+v.2+l.2+16)
    ok w := by simp only [(x.part e).ok,(y.part e).ok,(z.part e).ok];rfl
    fee w := by
      have f := (x.part e).fee w.1
      have g := (y.part e).fee w.2.1
      have h := (z.part e).fee w.2.2
      dsimp only [digits]
      omega }
  join i e := {
    run w :=
      let u := (x.merge e).run (w.1.1,w.2.1)
      let v := (y.merge e).run (w.1.2.1,w.2.2.1)
      let l := (z.merge e).run (w.1.2.2,w.2.2.2)
      ((u.1,v.1,l.1),u.2+v.2+l.2+16)
    ok w := by simp only [(x.merge e).ok,(y.merge e).ok,(z.merge e).ok];rfl
    fee w := by
      have f := (x.merge e).fee (w.1.1,w.2.1)
      have g := (y.merge e).fee (w.1.2.1,w.2.2.1)
      have h := (z.merge e).fee (w.1.2.2,w.2.2.2)
      dsimp only [digits]
      omega }

end ThinMatmul.RawPort.Vector
