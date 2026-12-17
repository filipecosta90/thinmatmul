import ThinMatmul.WindowAction

/-!
# Coordinate chart at a scheduled split

The first coordinate varies just the chosen digit and the working
part at its root. The second coordinate is a full address at the
fixed labels. Its component at the active root is ignored. This
avoids any permutation or product-size bound on the remaining roots.
-/
namespace ThinMatmul.BlockVariance.Reader.Cursor
open Lean.Grind WindowShear SpareCopies
open ThinMatmul.Window.Slice (At embed)
universe u
variable {K : Type u} [CommRing K] {N : Nat} {a b : Reader K N} {l : List (Reader K N)}
    (i : Cursor a l) (k : Fin a.m) (q : Word l)
local instance (a : Reader K N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

abbrev Part := At (i.Agrees k q) (Window.Point a.shape)
abbrev Index := Sigma (i.Part k q)

def locate (z : i.Index k q × Fiber l q) : Space l :=
  i.put z.2.val (embed (i.Agrees k q) z.1)

theorem locate_label (x : i.Index k q) (z : Fiber l q) :
    coordLabels (roots l) (i.locate k q (x,z)) = i.replace q x.1.val := by
  rw [locate,i.put_label,z.property]
  rfl

theorem closed (s : Split a) (eq : s.k = k) :
    Window.Slice.Closed (i.Agrees k q) (s.move a.large) := by
  intro x hx y hy
  have near : y ∈ a.D.near s.k x := hy
  rw [eq] at near
  have same := ((a.D.mem_near k x y).mp near).1
  exact fun j hj => (same j hj).trans (hx j hj)

def chart (s : Split a) (eq : s.k = k) :
    Window.Chart K (Space l) (N^192) (N^5) where
  X := Subtype (i.Agrees k q)
  I := i.Part k q
  J := Fiber l q
  labels := Window.Slice.names _ a.D.schedule
  parts := Window.Slice.parts _ (ReaderResidue.parts a.shape)
  eq := inferInstanceAs (DecidableEq (Sigma (At (i.Agrees k q) (Window.Point a.shape))))
  locate := i.locate k q
  move := Window.Slice.move _ _ (i.closed k q s eq)

def hereAt (z : Fiber l q) : i.Index k q :=
  ⟨⟨(i.read z.val).1,by rw [i.read_label,z.property]; exact fun _ _ => rfl⟩,(i.read z.val).2⟩

theorem located (z : Fiber l q) : i.locate k q (i.hereAt k q z,z) = z.val :=
  i.put_read z.val

theorem edge (s : Split a) (eq : s.k = k) (z : Fiber l q)
    (x : i.Index k q) (h : x.1 ∈ (i.chart k q s eq).move.near (i.hereAt k q z).1) :
    Edge l z.val (i.locate k q (x,z)) := by
  have near : x.1.val ∈ a.D.near s.k (i.read z.val).1 :=
    (Window.Slice.mem _ _ (i.closed k q s eq) _ _).mp h
  rw [i.read_label,z.property] at near
  unfold Edge
  rw [i.locate_label,z.property]
  exact i.changed q s.k x.1.val near

variable (d : Word l → Split a)

def Fixed := ∀ x, i.Agrees k q x → d (i.replace q x) = d q

theorem model (eq : (d q).k = k) (fix : i.Fixed k q d) :
    (i.chart k q (d q) eq).Models (i.action d) := by
  constructor
  · intro v
    funext y
    obtain ⟨x,z⟩ := y
    change (Window.onParts (d (coordLabels _ (i.locate k q (x,z)))).diag).f
      (v ∘ i.put (i.locate k q (x,z))) (i.read (i.locate k q (x,z))) = _
    erw [i.locate_label k q x z,fix x.1.val x.1.property,locate,i.read_put,
      show v ∘ i.put (i.put z.val (embed (i.Agrees k q) x)) = v ∘ i.put z.val from
        funext fun t => congrArg v (i.put_put z.val _ t)]
    rfl
  · intro v
    funext y
    obtain ⟨x,z⟩ := y
    change (d (coordLabels _ (i.locate k q (x,z)))).map
      (v ∘ i.put (i.locate k q (x,z))) (i.read (i.locate k q (x,z))) = _
    erw [i.locate_label k q x z,fix x.1.val x.1.property,locate,i.read_put,
      show v ∘ i.put (i.put z.val (embed (i.Agrees k q) x)) = v ∘ i.put z.val from
        funext fun t => congrArg v (i.put_put z.val _ t)]
    have r := Window.Slice.action _ _ (i.closed k q (d q) eq) (v ∘ i.put z.val)
    rw [Window.Split.exact_move] at r
    exact (congrFun r x).symm

end ThinMatmul.BlockVariance.Reader.Cursor
