import ThinMatmul.Descent
import ThinMatmul.IntegralCombine
import ThinMatmul.OuterSubstitution

/-!
# Short lists for integer tensors with arbitrary shapes

A product selects one ordinary input entry or one of the additional
forms. Projecting from a free algebra must preserve this distinction.
The scalar obtained from projecting an entry goes onto the output leg.
-/
namespace ThinMatmul.IntegralList
open Lean.Grind MultiTensor ScanCircuit Copies
universe u
variable {L : Type u} [CommRing L] {T : Tensor Int} [DecidableEq T.X]
  {a r e : Nat}

structure ListForm (L : Type u) (T : Tensor Int) (r e : Nat) where
  extra : Fin e → T.X → L
  choose : Fin r → T.X ⊕ Fin e
  right : Fin r → T.Y → L
  output : Fin r → T.Z → L

namespace ListForm
variable (F : ListForm L T r e)

def row : T.X ⊕ Fin e → T.X → L
  | .inl x => fun i => if i = x then 1 else 0
  | .inr t => F.extra t

def coeff (x : T.X) (y : T.Y) (z : T.Z) :=
  sumOn (List.finRange r) fun w =>
    F.output w z * (F.row (F.choose w) x * F.right w y)

def multiple (d : Int → L) (m : Int) :=
  ∀ x ∈ T.xs, ∀ y ∈ T.ys, ∀ z ∈ T.zs, F.coeff x y z = d (m*T.coeff x y z)

variable (D : Coordinates Int L a)

def first (i : Fin a) : T.X ⊕ Fin e → T.X ⊕ Fin (e*a)
  | .inl x => .inl x
  | .inr t => .inr (combine t i)

def factor (i : Fin a) : T.X ⊕ Fin e → Int
  | .inl _ => D.coord i 1
  | .inr _ => 1

def project : ListForm Int T (r*(a*a)) (e*a) where
  extra t x := D.coord (minor D.pos t) (F.extra (major D.pos t) x)
  choose j := first (major D.pos (minor (Nat.mul_pos D.pos D.pos) j))
    (F.choose (major (Nat.mul_pos D.pos D.pos) j))
  right j y := D.coord (minor D.pos (minor (Nat.mul_pos D.pos D.pos) j))
    (F.right (major (Nat.mul_pos D.pos D.pos) j) y)
  output j z :=
    let w := major (Nat.mul_pos D.pos D.pos) j
    let i := major D.pos (minor (Nat.mul_pos D.pos D.pos) j)
    let k := minor D.pos (minor (Nat.mul_pos D.pos D.pos) j)
    D.weight (F.output w z) i k * factor D i (F.choose w)

theorem project_row (j : T.X ⊕ Fin e) (x : T.X) (i : Fin a) :
    D.coord i (F.row j x) = factor D i j * (F.project D).row (first i j) x := by
  cases j with
  | inl t =>
    have hz := D.add i 0 0
    rw [Semiring.add_zero] at hz
    by_cases h : x = t <;> simp [row,first,factor,h] <;> omega
  | inr t => simp [row,first,factor,project]

theorem coefficient (x : T.X) (y : T.Y) (z : T.Z) :
    (F.project D).coeff x y z = D.coord D.index (F.coeff x y z) := by
  rw [coeff,coeff,← sum_blocks,D.sum]
  apply congrArg (sumOn _)
  funext w
  rw [← sum_blocks,D.product]
  apply congrArg (sumOn _)
  funext i
  apply congrArg (sumOn _)
  funext j
  rw [F.project_row D]
  simp only [project,major_combine,minor_combine]
  grind

theorem projection {m : Int} (ok : F.multiple D.embed m) :
    (F.project D).multiple id m := by
  intro x hx y hy z hz
  rw [F.coefficient,ok x hx y hy z hz,D.retract]; rfl

end ListForm
end ThinMatmul.IntegralList
