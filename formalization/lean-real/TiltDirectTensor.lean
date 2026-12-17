import TiltDirectStreams

/-! Tensor powering of the ordered coefficient sequence, using only
copies, concatenation, and the two integer dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Direct
open Lean.Grind Transpose GroupedRect
open BoundedBank (Allowed)

def powered {T : Type} (a b : ℕ) (xs : List T) : ℕ → List T
  | 0 => []
  | 1 => xs
  | t+2 => copies a (powered a b xs (t+1)) ++ copies (b^(t+1)) xs

theorem powered_map {T U : Type} (f : T → U) (a b : ℕ) (xs : List T) (t : ℕ) :
    (powered a b xs t).map f = powered a b (xs.map f) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases t with
    | zero => rfl
    | succ t => rw [powered,List.map_append,copies_map,copies_map,ih,powered]

open ScanCircuit PowerDigits
variable {K : Type} [Lean.Grind.CommRing K] {A B : Type} {X Y : ℕ → Type}
variable (b : Axis B Y) (a : Axis A X) (F : B → A → K)
  (C : Network K A B)
variable {permit : K → Prop} [DecidableEq A] [∀ t, DecidableEq (Y t)]

omit [Lean.Grind.CommRing K] [DecidableEq A] in
theorem carry {P Q : Network K A B → Prop} (eq : P = Q) (e : Subtype P = Subtype Q)
    (i : Subtype P) {z : List K} (h : scalars i.val.gates = z) :
    scalars (e.mp i).val.gates = z := by subst Q;exact h

omit [Lean.Grind.CommRing K] [DecidableEq A] in
theorem back {P Q : Network K A B → Prop} (eq : P = Q) (e : Subtype Q = Subtype P)
    (i : Subtype P) {z : List K} (h : scalars i.val.gates = z) :
    scalars (e.mpr i).val.gates = z := by subst Q;exact h

theorem power_next (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : ℕ) :
    scalars (Compute.network_succ b a F C hc ok t).1.gates =
      powered a.base.size b.base.size (scalars C.gates) (t+1) := by
  induction t with
  | zero =>
    unfold Compute.network_succ
    dsimp only
    repeat
      first | apply carry | apply back
      · simp
    rfl
  | succ t ih =>
    let L := repeatNetwork a.base a.distinct (Compute.network_succ b a F C hc ok t).1
    let R := repeatNetwork (b.items (t+1)) (b.nd (t+1)) C
    let Q := (Renaming.swap (Y (t+1)) A).rename (Renaming.swap (Y (t+1)) B) R
    have left : scalars L.gates = copies a.base.size
        (scalars (Compute.network_succ b a F C hc ok t).1.gates) :=
      repeat_rows a.base.entries _
    have right : scalars Q.gates = copies (b.items (t+1)).size (scalars C.gates) :=
      repeat_rows (b.items (t+1)).entries _
    refine (link L Q).trans ?_
    rw [left,right,b.size,ih,powered]

theorem power_all (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : ℕ) :
    scalars (Compute.network_allowed b a F C hc ok t).1.gates =
      powered a.base.size b.base.size (scalars C.gates) t := by
  cases t with
  | zero => rfl
  | succ t => exact power_next b a F C hc ok t

end ThinMatmul.BudgetTransfer.Flat.Direct
