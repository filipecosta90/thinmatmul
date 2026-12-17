import RegSketch

namespace ThinMatmul.WireNames
open Lean.Grind ScanCircuit Transpose GroupedRect PowerDigits
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {A B : Type} {X Y : Nat → Type}
variable (b : Axis B Y) (a : Axis A X) (F : B → A → K)
  (C : Network K A B)
variable {permit : K → Prop} [DecidableEq A] [∀ t, DecidableEq (Y t)]

variable {M d : Nat}

def carry {P Q : Network K A B → Prop} (eq : P = Q) (e : Subtype P = Subtype Q)
    (i : Subtype P) (h : Labels M d i.val.Reg) : Labels M d (e.mp i).val.Reg := by
  subst Q
  exact h

def back {P Q : Network K A B → Prop} (eq : P = Q) (e : Subtype Q = Subtype P)
    (i : Subtype P) (h : Labels M d i.val.Reg) : Labels M d (e.mpr i).val.Reg := by
  subst Q
  exact h

def power_next (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat)
    (up : 2 ≤ M) (h : Labels M 3 C.Reg) (base : Labels M 5 A)
    (out : ∀ i, i ≤ t+1 → Labels M 5 (Y i)) : Labels M (7*(t+1)+3) (Compute.network_succ b a F C hc ok t).1.Reg := by
  match t with
  | 0 =>
    unfold Compute.network_succ
    dsimp only
    repeat
      first | apply carry | apply back
      · simp
    exact h.extend (by omega)
  | t+1 =>
    let L := repeatNetwork a.base a.distinct (Compute.network_succ b a F C hc ok t).1
    let R := repeatNetwork (b.items (t+1)) (b.nd (t+1)) C
    let Q := (Renaming.swap (Y (t+1)) A).rename (Renaming.swap (Y (t+1)) B) R
    let prev := power_next hc ok t up h base (fun i he => out i (by omega))
    let u : Labels M 9 Q.Reg := (out (t+1) (by omega)).pair h
    let v : Labels M (5+(7*(t+1)+3)+1) L.Reg := base.pair prev
    exact (v.plus u up).extend (by omega)

def powered (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat)
    (up : 2 ≤ M) (h : Labels M 3 C.Reg) (base : Labels M 5 A)
    (out : ∀ i, i ≤ t → Labels M 5 (Y i)) : Labels M (7*t+3) (Compute.network_allowed b a F C hc ok t).1.Reg := by
  cases t with
  | zero => exact (.zero M : Labels M 0 Unit).extend (by omega)
  | succ t => exact power_next b a F C hc ok t up h base out

end ThinMatmul.WireNames
