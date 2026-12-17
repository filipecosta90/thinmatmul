import ThinMatmul.ReaderResidueStep

/-!
# Embedding the active coordinates in a larger part

A chart names each active position and supplies a partial inverse.
Off the chart both directions of the extended matrix are the identity.
Charts compose, so a prefix may include the earlier basis reindexings
before selecting the next rounded active region.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind
open ThinMatmul.SpareCopies (Linear plus scale Vec Op)
universe u
variable {I J L : Type} {K : Type u} [CommRing K]

structure Chart (I J : Type) where
  put : I → J
  get : J → Option I
  left : ∀ i, get (put i) = some i
  right : ∀ j i, get j = some i → put i = j

namespace Chart
variable (e : Chart I J)

def same (I : Type) : Chart I I :=
  ⟨id,some,fun _ => rfl,fun _ _ h => (Option.some.inj h).symm⟩

def ofIso (f : Iso I J) : Chart I J :=
  ⟨f.run,fun j => some (f.undo j),fun i => congrArg some (f.left i),
    fun j _ h => (congrArg f.run (Option.some.inj h).symm).trans (f.right j)⟩

def thenDo (f : Chart J L) : Chart I L where
  put i := f.put (e.put i)
  get z := (f.get z).bind e.get
  left i := by simp [f.left,e.left]
  right z i h := by
    cases a : f.get z with
    | none => simp [a] at h
    | some j =>
      rw [a] at h
      exact (congrArg f.put (e.right j i h)).trans (f.right z j a)

def take (x : Vec K J) : Vec K I := fun i => x (e.put i)

def extend (f : Op K I) (x : Vec K J) (j : J) : K :=
  match e.get j with
  | none => x j
  | some i => f (e.take x) i

omit [CommRing K] in
theorem get_active (f : Op K I) (x : Vec K J) (j : J) (i : I) (a : e.get j = some i) :
    e.extend f x j = f (e.take x) i := by rw [extend,a]

omit [CommRing K] in
theorem active (f : Op K I) (x : Vec K J) (i : I) :
    e.extend f x (e.put i) = f (e.take x) i := e.get_active f x _ i (e.left i)

omit [CommRing K] in
theorem idle (f : Op K I) (x : Vec K J) (j : J) (a : e.get j = none) :
    e.extend f x j = x j := by rw [extend,a]

omit [CommRing K] in
theorem take_extend (f : Op K I) (x : Vec K J) :
    e.take (e.extend f x) = f (e.take x) := funext fun i => e.active f x i

theorem extend_linear (f : Op K I) (hf : Linear f) : Linear (e.extend f) := by
  constructor
  · intro x y; funext j
    cases a : e.get j with
    | none => simp only [plus,e.idle _ _ _ a]
    | some i =>
      simp only [plus,e.get_active _ _ _ _ a]
      exact congrFun (hf.add (e.take x) (e.take y)) i
  · intro c x; funext j
    cases a : e.get j with
    | none => simp only [scale,e.idle _ _ _ a]
    | some i =>
      simp only [scale,e.get_active _ _ _ _ a]
      exact congrFun (hf.mul c (e.take x)) i

omit [CommRing K] in
theorem extend_cancel (f g : Op K I) (inv : ∀ v, f (g v) = v) (x : Vec K J) :
    e.extend f (e.extend g x) = x := by
  funext j
  cases a : e.get j with
  | none => rw [e.idle _ _ _ a,e.idle _ _ _ a]
  | some i =>
    rw [e.get_active _ _ _ _ a,e.take_extend,inv,take,e.right j i a]

def lift (A : SpareCopies.Iso K I) : SpareCopies.Iso K J where
  f := e.extend A.f
  g := e.extend A.g
  lf := e.extend_linear _ A.lf
  lg := e.extend_linear _ A.lg
  fg := e.extend_cancel _ _ A.fg
  gf := e.extend_cancel _ _ A.gf

end Chart
end ThinMatmul.ReaderResidue
