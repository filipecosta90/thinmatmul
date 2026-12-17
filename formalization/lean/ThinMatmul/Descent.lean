import ThinMatmul.Copies

/-!
Appendix D of the finite formula companion. Restrict both inputs to a subfield, and take a coordinate
which retracts the field inclusion. A formula with r products and e
extra forms over a degree-a extension gives r·a² products and e·a
extra forms over the base field. The proof only needs a coordinate
system, so it also applies to free algebras with a suitable retraction.
-/
namespace ThinMatmul.Copies
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.Transpose
universe u v
variable {K : Type u} {L : Type v} [CommRing K] [CommRing L]
  {I : Type} {a d b k r e : Nat}

@[simp] theorem major_combine (pos : 0 < b) (i : Fin d) (j : Fin b) :
    major pos (combine i j) = i := by
  apply Fin.ext
  simp [major,combine,Nat.mul_comm i.val b,Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt]

@[simp] theorem minor_combine (pos : 0 < b) (i : Fin d) (j : Fin b) :
    minor pos (combine i j) = j := by
  apply Fin.ext
  simp [minor,combine,Nat.mod_eq_of_lt j.isLt]

structure Coordinates (K : Type u) (L : Type v) [CommRing K] [CommRing L] (a : Nat) where
  embed : K → L
  mul : ∀ x y, embed (x*y) = embed x * embed y
  base : Fin a → L
  coord : Fin a → L → K
  add : ∀ i x y, coord i (x+y) = coord i x + coord i y
  linear : ∀ i x y, coord i (x * embed y) = coord i x * y
  expand : ∀ x, sumOn (List.finRange a) (fun i => base i * embed (coord i x)) = x
  index : Fin a
  retract : ∀ x, coord index (embed x) = x

namespace Coordinates
variable (D : Coordinates K L a)

include D in
theorem pos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) D.index.isLt

theorem sum (i : Fin a) (l : List I) (f : I → L) :
    D.coord i (sumOn l f) = sumOn l (fun j => D.coord i (f j)) := by
  induction l with
  | nil =>
    have h := D.add i 0 0
    rw [Semiring.add_zero] at h
    simp only [sumOn_nil]; grind
  | cons j l ih => rw [sumOn_cons, D.add, ih, sumOn_cons]

theorem pair (i : Fin a) (l : List I) (c : I → L) (X : I → K) :
    D.coord i (pairing l c (D.embed ∘ X)) = pairing l (D.coord i ∘ c) X := by
  change D.coord i (sumOn l (fun j => c j * D.embed (X j))) = _
  rw [D.sum]
  simp only [D.linear]; rfl

def weight (z : L) (i j : Fin a) := D.coord D.index (z * (D.base i * D.base j))

theorem product (z x y : L) :
    D.coord D.index (z * (x*y)) =
    sumOn (List.finRange a) (fun i => sumOn (List.finRange a) (fun j =>
       D.weight z i j * (D.coord i x * D.coord j y))) := by
  have term (i j : Fin a) :
      D.weight z i j * (D.coord i x * D.coord j y) =
        D.coord D.index (z * ((D.base i * D.embed (D.coord i x)) *
          (D.base j * D.embed (D.coord j y)))) := by
    unfold weight
    rw [← D.linear, D.mul]
    congr 1
    grind
  simp only [term, ← D.sum, sumOn_mul, D.expand, ← mul_out]

end Coordinates

namespace Formula
variable (F : Formula L d b k r e) (D : Coordinates K L a)

def selectRow (i : Fin a) : Row d b e → Row d b (e*a)
  | .inl q => .inl q
  | .inr l => .inr (combine l i)

def scale (i : Fin a) : Row d b e → K
  | .inl _ => D.coord i 1
  | .inr _ => 1

def descend : Formula K d b k (r*(a*a)) (e*a) where
  extra l x := D.coord (minor D.pos l) (F.extra (major D.pos l) x)
  choose u := selectRow (major D.pos (minor (Nat.mul_pos D.pos D.pos) u))
    (F.choose (major (Nat.mul_pos D.pos D.pos) u))
  right u y := D.coord (minor D.pos (minor (Nat.mul_pos D.pos D.pos) u))
    (F.right (major (Nat.mul_pos D.pos D.pos) u) y)
  output o u :=
    let w := major (Nat.mul_pos D.pos D.pos) u
    let i := major D.pos (minor (Nat.mul_pos D.pos D.pos) u)
    let j := minor D.pos (minor (Nat.mul_pos D.pos D.pos) u)
    D.weight (F.output o w) i j * scale D i (F.choose w)

theorem left_descend (X : XIndex d b → K) (i : Fin a) (q : Row d b e) :
    D.coord i (F.left (D.embed ∘ X) q) =
    scale D i q * (F.descend D).left X (selectRow i q) := by
  cases q with
  | inl x =>
    change D.coord i (D.embed (X x)) = D.coord i 1 * X x
    rw [← D.linear,Semiring.one_mul]
  | inr l =>
    simp only [left,scale,selectRow,descend,major_combine,minor_combine,Semiring.one_mul]
    exact D.pair i _ _ _


theorem term_descend (X : XIndex d b → K) (Y : YIndex d b k → K) (o : YIndex d b k)
    (w : Fin r) :
    let G := F.descend D
    sumOn (List.finRange (a*a)) (fun q =>
      G.output o (combine w q) * (G.left X (G.choose (combine w q)) *
        pairing (schedule d b k).entries (G.right (combine w q)) Y)) =
    D.coord D.index (F.output o w * (F.left (D.embed ∘ X) (F.choose w) *
      pairing (schedule d b k).entries (F.right w) (D.embed ∘ Y))) := by
  dsimp only
  rw [← sum_blocks, D.product]
  apply congrArg (sumOn _)
  funext i
  apply congrArg (sumOn _)
  funext j
  rw [F.left_descend D, D.pair]
  simp only [descend,major_combine,minor_combine,Function.comp_def]
  grind

theorem descend_correct (ok : F.Correct) : (F.descend D).Correct := by
  intro X Y c i l
  rw [← sum_blocks]
  have eq := congrArg (D.coord D.index) (ok (D.embed ∘ X) (D.embed ∘ Y) c i l)
  rw [D.sum, D.sum] at eq
  simp only [Function.comp_apply, ← D.mul,D.retract] at eq
  refine Eq.trans ?_ eq
  apply congrArg (sumOn _)
  funext w
  exact F.term_descend D X Y (c,i,l) w

end Formula
end ThinMatmul.Copies
