import StraightSourceDebitBase

namespace ThinMatmul.SourceDebit
open Lean.Grind ScanCircuit Transpose GroupedRect PowerDigits
open BoundedBank (Allowed)
universe w
variable {K : Type w} [CommRing K] {A B : Type} {X Y : Nat → Type}
variable (b : Axis B Y) (a : Axis A X) (F : B → A → K)
  (C : Network K A B)
variable {permit : K → Prop} [DecidableEq A] [∀ t, DecidableEq (Y t)]

omit [CommRing K] [DecidableEq A] in
theorem carry {P Q : Network K A B → Prop} (eq : P = Q) (e : Subtype P = Subtype Q)
    (i : Subtype P) (h : compact i.val) : compact (e.mp i).val := by
  subst Q
  exact h

omit [CommRing K] [DecidableEq A] in
theorem back {P Q : Network K A B → Prop} (eq : P = Q) (e : Subtype Q = Subtype P)
    (i : Subtype P) (h : compact i.val) : compact (e.mpr i).val := by
  subst Q
  exact h

theorem power_next (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat)
    (h : compact C) : compact (Compute.network_succ b a F C hc ok t).1 := by
  induction t with
  | zero =>
    unfold Compute.network_succ
    dsimp only
    repeat
      first | apply carry | apply back
      · simp
    exact h
  | succ t ih =>
    let L := repeatNetwork a.base a.distinct (Compute.network_succ b a F C hc ok t).1
    let R := repeatNetwork (b.items (t+1)) (b.nd (t+1)) C
    let Q := (Renaming.swap (Y (t+1)) A).rename (Renaming.swap (Y (t+1)) B) R
    have u : compact Q := copies _ (b.nd _) h
    have v : compact L := copies _ a.distinct ih
    exact link v u

theorem powered (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat)
    (h : compact C) : compact (Compute.network_allowed b a F C hc ok t).1 := by
  cases t with
  | zero => exact Nat.le_refl 0
  | succ t => exact power_next b a F C hc ok t h

end ThinMatmul.SourceDebit
