import ThinMatmul.WindowFrame

/-!
# Deriving all the earlier factorizations

At the same root the earlier action just contributes a diagonal
within each part. At any other root it contributes a linear operator
on the fixed fiber, common to the entire one-digit slice. This
distinction is decidable by the positions of the roots alone.
-/
namespace ThinMatmul.BlockVariance.Reader.Cursor
open Lean.Grind WindowShear SpareCopies
open ThinMatmul.Window.Slice (embed)
universe u
variable {K : Type u} [CommRing K] {N : Nat} {a b : Reader K N} {l : List (Reader K N)}
    (i : Cursor a l) (k : Fin a.m) (q : Word l) (s : Split a)
local instance (a : Reader K N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq
variable (eq : s.k = k)

def sameFactor (d : Word l → Split a) :
    (i.chart k q s eq).Factorization (i.action d).diag where
  D x := (d (i.replace q x.val)).diag x.val
  B := id
  linear := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  acts := by
    intro v
    funext y
    obtain ⟨x,z⟩ := y
    change (Window.onParts (d (coordLabels _ (i.locate k q (x,z)))).diag).f
      (v ∘ i.put (i.locate k q (x,z))) (i.read (i.locate k q (x,z))) = _
    erw [i.locate_label k q x z,locate,i.read_put,
      show v ∘ i.put (i.put z.val (embed (i.Agrees k q) x)) = v ∘ i.put z.val from
        funext fun t => congrArg v (i.put_put z.val _ t)]
    rfl

variable (j : Cursor b l) (d : Word l → Split b)

def otherFactor (ne : i.index ≠ j.index)
    (fix : ∀ x, i.Agrees k q x → d (i.replace q x) = d q) :
    (i.chart k q s eq).Factorization (j.action d).diag where
  D := Window.unit K (i.Part k q)
  B := j.other d q
  linear := j.other_linear d q
  acts := by
    intro v
    funext y
    obtain ⟨x,z⟩ := y
    exact j.other_action d i ne q v z (embed (i.Agrees k q) x) (fix _ x.1.property)

def factor (fix : i.index ≠ j.index → ∀ x, i.Agrees k q x → d (i.replace q x) = d q) :
    (i.chart k q s eq).Factorization (j.action d).diag := by
  by_cases e : i.index = j.index
  · have ba : b = a := (i.equal j e).elim (fun p _ => p)
    subst b
    have ji : j = i := by obtain ⟨he,h⟩ := i.equal j e; exact h
    subst j
    exact i.sameFactor k q s eq d
  · exact i.otherFactor k q s eq j d e (fix e)

end ThinMatmul.BlockVariance.Reader.Cursor
