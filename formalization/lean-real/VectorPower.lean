import VectorTree
import VectorRadix
import StraightPowered
set_option cleanup.letToHave false
set_option maxHeartbeats 450000

namespace ThinMatmul.RawPort.Vector
open Lean.Grind ScanCircuit Transpose GroupedRect PowerDigits
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {A B : Type} {X Y : Nat → Type}
variable (b : Axis B Y) (a : Axis A X) (F : B → A → K)
  (C : Network K A B)
variable {permit : K → Prop} [DecidableEq A] [∀ t, DecidableEq (Y t)]

variable {u k d : Nat}

def carry {P Q : Network K A B → Prop} (eq : P = Q) (e : Subtype P = Subtype Q)
    (i : Subtype P) (h : Program i.val d) : Program (e.mp i).val d := by
  subst Q
  exact h

def back {P Q : Network K A B → Prop} (eq : P = Q) (e : Subtype Q = Subtype P)
    (i : Subtype P) (h : Program i.val d) : Program (e.mpr i).val d := by
  subst Q
  exact h

private def digit (a : Axis A X) : Renaming A (X 1) where
  «to» i := a.join 0 i a.unit
  back j := (a.split 0 j).1
  first i := by rw [a.proj]
  second j := by rw [← a.single (a.split 0 j).2,a.back]

private def readOut (c : AxisCode a 1 k) : Read (digit a).to k where
  run v := (c.join 0 le_rfl).run (v,a.unit)
  ok v := (c.join 0 le_rfl).ok (v,a.unit)
  fee v := (c.join 0 le_rfl).fee (v,a.unit)

private def readIn (c : AxisCode a 1 k) : Read (digit a).back k where
  run v := let w := (c.split 0 le_rfl).run v; (w.1.1,w.2)
  ok v := congrArg Prod.fst ((c.split 0 le_rfl).ok v)
  fee v := (c.split 0 le_rfl).fee v

def AxisCode.trim {e n : ℕ} {a : Axis A X} (c : AxisCode a n k) (h : e ≤ n) : AxisCode a e k :=
  ⟨c.base, fun i le => c.items i (le.trans h), fun i le => c.split i (le.trans h),
    fun i le => c.join i (le.trans h)⟩

def powerCost (u k t : ℕ) := (t+1)*(3*u+6*k+512)

def power_next (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat)
    (h : Program C u) (ac : AxisCode a (t+1) k) (bc : AxisCode b (t+1) k) :
    Program (Compute.network_succ b a F C hc ok t).1 (powerCost u k (t+1)) := by
  match t with
  | 0 =>
    unfold Compute.network_succ
    dsimp only
    repeat
      first | apply carry | apply back
      · simp
    exact (h.rename (digit a) (digit b)
      (readOut _ ac) (readOut _ bc) (readIn _ ac) (readIn _ bc)).widen (by
        unfold powerCost; omega)
  | t+1 =>
    let prev := power_next hc ok t h (ac.trim (Nat.le_succ _)) (bc.trim (Nat.le_succ _))
    let L := Program.copies ac.base a.distinct prev
    let R := (Program.copies (bc.items (t+1) (Nat.le_succ _)) (b.nd _) h).swap
    exact ((L.serial R).rename (a.combine _) (b.combine _)
      (ac.join _ le_rfl) (bc.join _ le_rfl) (ac.split _ le_rfl) (bc.split _ le_rfl)).widen (by
        unfold powerCost
        rw [Nat.succ_mul (t+1+1)]
        omega)

def powered (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat)
    (ht : 0 < t) (h : Program C u) (ac : AxisCode a t k) (bc : AxisCode b t k) :
    Program (Compute.network_allowed b a F C hc ok t).1 (powerCost u k t) := by
  cases t with
  | zero => omega
  | succ t => exact power_next b a F C hc ok t h ac bc

end ThinMatmul.RawPort.Vector
