import RouteComplete

namespace ThinMatmul.LiveCap.Inventory

open PackedBranch (Job)
open PackedBranch.Parallel ReaderSwap ReaderResidue
open scoped Classical
noncomputable section
universe u
variable {R : Type u} [Lean.Grind.CommRing R] {j : Job}
  {W : ℕ} {q : Bool}

/-- Two concrete elementary-reader positions, including the base chart and
orientation of the chosen shared index. We record neither matrix coefficients
nor their agreement. -/
structure Cell (q : Bool) where
  N : ℕ
  m : ℕ
  D : Digits N m
  k : Fin m
  T : D.Labels → Shape N
  f : Rounds D k T
  c : Safe D k
  b : D.Labels
  l : D.Labels
  eb : f.select b = some c.toChoice
  el : f.select l = some c.toChoice
  i : (c.base.orient c.other).Point
  t : (c.child q).Point

namespace Cell
variable (z : Cell q)

def value (R : Type u) [Lean.Grind.CommRing R] : R :=
  (z.f.split R).map (Layer.delta (later z.f z.c z.l z.el z.t))
    (original z.f z.c z.b z.eb z.i)

def fixed := kept z.c z.b z.l z.i z.t

def Align (W : ℕ) (r : ℕ) (v : Bool) (y x : Code) : Prop :=
  z.D.second z.k = v ∧ r = z.c.toChoice.active.site.h ∧ W = z.c.toChoice.activeSize ∧
  (z.l z.k).1 = q ∧ y = record (D:=z.D) z.k z.l z.t ∧
  x = record (D:=z.D) z.k z.b z.i

def MatchY (u : Method R j) (W : ℕ) (y : NextY u W q) (x : PrevY u W) : Prop :=
  z.Align W j.r false (newCode q y) (oldCode x) ∧
  ∃ (hr : 0 < j.r) (count : p false (z.D.n z.k) = j.p+1)
      (size : j.b = z.D.n z.k * j.r),
    u = Method.first R (z.D.pos z.k) hr count size

theorem valueY (u : Method R j) (y : NextY u W q) (x : PrevY u W)
    (ok : z.MatchY u W y x) :
    z.value R = if z.fixed then kernelY u W q y x else 0 := by
  obtain ⟨⟨hs,eq,w,rank,post,pre⟩,hr,count,size,canon⟩ := ok
  unfold fixed
  exact completeY z.f z.c z.b z.l z.eb z.el z.i z.t u hs hr count size canon eq w
    rank y x post pre


def MatchZ (u : Method R j) (W : ℕ) (y : NextZ u W q) (x : PrevZ u W) : Prop :=
  z.Align W j.r true (newCode q y) (oldCode x) ∧
  ∃ (hr : 0 < j.r) (count : p true (z.D.n z.k) = j.p+1)
      (size : j.c = z.D.n z.k * j.r),
    u = Method.last R (z.D.pos z.k) hr count size

theorem valueZ (u : Method R j) (y : NextZ u W q) (x : PrevZ u W)
    (ok : z.MatchZ u W y x) :
    z.value R = if z.fixed then kernelZ u W q y x else 0 := by
  obtain ⟨⟨hs,eq,w,rank,post,pre⟩,hr,count,size,canon⟩ := ok
  unfold fixed
  exact completeZ z.f z.c z.b z.l z.eb z.el z.i z.t u hs hr count size canon eq w
    rank y x post pre

end Cell
end
end ThinMatmul.LiveCap.Inventory
