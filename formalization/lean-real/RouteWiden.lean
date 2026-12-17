import RouteFlow
import ChainTrimPool

/-! Trim all three dot registers to their retained rectangles once,
before entering the fixed grid of the first window. The block's
output size is always computed from the original incoming dots. -/
namespace ThinMatmul.PackedBranch.Parallel.Flow
open PackedRestriction (Tree)
open PackedHistory (History)
open IntegralAlgebra.VectorBranch (On)
noncomputable section
variable {K : Type} [Lean.Grind.CommRing K] {s H : ℕ} {V W D : Dots} {F G : Shapes s}
    {jobs : List Job} {pool : Pools} {P : Plan s jobs F G}

def widen (f : Flow K s W P D) (fit : Fits D V) (I : ℕ) :
    Tree (jobs.map Job.batch) ((config I V F).tensor K) ((config I W G).tensor K) :=
  (f.compile I).prepend (trim K I F fit)

theorem widen_at (f : Flow K s W P D) (fit : Fits D V) (I : ℕ)
    (h : History (jobs.map Job.batch))
    (y : On ((config I W G).tensor K).xs) (x : On ((config I D F).tensor K).xs) :
    ((f.widen fit I).run h).maps.left y.val (trimX K I F fit x).val =
      ((f.compile I).run h).maps.left y.val x.val :=
  trimX_on K I F fit x (((f.compile I).run h).maps.left y.val)

theorem widen_off (f : Flow K s W P D) (fit : Fits D V) (I : ℕ)
    (h : History (jobs.map Job.batch))
    (y : On ((config I W G).tensor K).xs) (x : On ((config I V F).tensor K).xs)
    (miss : ∀ z, trimX K I F fit z ≠ x) :
    ((f.widen fit I).run h).maps.left y.val x.val = 0 :=
  trimX_off K I F fit x miss (((f.compile I).run h).maps.left y.val)

structure Crop (K : Type) [Lean.Grind.CommRing K] (s : ℕ) (W : Dots) {jobs : List Job}
    {F G : Shapes s} (P : Plan s jobs F G) (V : Dots) where
  D : Dots
  fit : Fits D V
  f : Flow K s W P D

namespace Crop

abbrev Selector (K : Type) [Lean.Grind.CommRing K] :=
  ∀ {s H : ℕ} {V : Dots} {F G : Shapes s} {l : List Job} {x : Pools},
    (P : Plan s l F G) → 0 < H → Pooled l H V x → Option (Crop K s (returned l H V) P V)

def reader (select : Selector K) : Group.Reader K where
  block P I pos ok :=
    match select P pos ok with
    | none => P.pool K I pos ok
    | some c => c.f.widen c.fit I

theorem reader_block (select : Selector K) (P : Plan s jobs F G)
    (I : ℕ) (pos : 0 < H) (ok : Pooled jobs H V pool)
    (c : Crop K s (returned jobs H V) P V) (picked : select P pos ok = some c) :
    (reader select).block P I pos ok = c.f.widen c.fit I := by
  simp only [reader,picked]

end Crop
end
end ThinMatmul.PackedBranch.Parallel.Flow
