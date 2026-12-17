import ThinMatmul.MonicCoordinates

/-!
# Towers of finite coordinate algebras

Composition uses the product basis, in row-major order. This lets
one adjoin several variables by imposing a separate monic relation
at each step.
-/

namespace ThinMatmul.Copies.Coordinates
open Lean.Grind ThinMatmul.ScanCircuit
universe u v w
variable {K : Type u} {L : Type v} {M : Type w}
  [CommRing K] [CommRing L] [CommRing M] {a b : Nat}

def trivial (K : Type u) [CommRing K] : Coordinates K K 1 where
  embed := id
  mul _ _ := rfl
  base _ := 1
  coord _ := id
  add _ _ _ := rfl
  linear _ _ _ := rfl
  expand x := by
    simp [List.finRange_succ,sumOn_cons,sumOn_nil,Semiring.one_mul,Semiring.add_zero]
  index := 0
  retract _ := rfl

variable (D : Coordinates K L a) (E : Coordinates L M b)

theorem ext {x y : L} (h : ∀ i, D.coord i x = D.coord i y) : x = y := by
  calc
    x = _ := (D.expand x).symm
    _ = _ := congrArg (sumOn _) (funext fun i => congrArg (fun v => D.base i * D.embed v) (h i))
    _ = y := D.expand y

theorem coord_embed (i : Fin a) (x : K) : D.coord i (D.embed x) = D.coord i 1 * x := by
  simpa only [Semiring.one_mul] using D.linear i 1 x

theorem embed_add (x y : K) : D.embed (x+y) = D.embed x + D.embed y := by
  apply D.ext
  intro i
  rw [D.add,D.coord_embed,D.coord_embed,D.coord_embed,Semiring.left_distrib]

theorem embed_sum {I : Type} (l : List I) (f : I → K) :
    D.embed (sumOn l f) = sumOn l (fun i => D.embed (f i)) :=
  Panel.through_total _ _ D.embed D.embed_add

def chain : Coordinates K M (b*a) where
  embed x := E.embed (D.embed x)
  mul x y := by rw [D.mul,E.mul]
  base i := E.base (major D.pos i) * E.embed (D.base (minor D.pos i))
  coord i x := D.coord (minor D.pos i) (E.coord (major D.pos i) x)
  add i x y := by rw [E.add,D.add]
  linear i x y := by rw [E.linear,D.linear]
  expand x := by
    rw [← sum_blocks]
    simp only [major_combine,minor_combine,Semiring.mul_assoc,← E.mul,
      sumOn_mul,← E.embed_sum,D.expand,E.expand]
  index := combine E.index D.index
  retract x := by rw [major_combine,minor_combine,E.retract,D.retract]

end ThinMatmul.Copies.Coordinates
