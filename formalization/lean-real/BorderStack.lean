import BorderStage

/-! Stacked diagonals. Each state may carry a passive tensor, for
example a second root. The total count of a successor includes all
predecessors and each history surviving the filter. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {I J : Type} {s : ℕ}

theorem rotate_back (A R : Tensor K) (V : Box) (n : ℕ) :
    Deg (source (A.prod R) V n) ((source A V n).prod R) := by
  let d := stocks K V
  have u := Deg.exchange A R (d 0)
  have v := (u.keep (d 1)).trans (Deg.exchange ..)
  have w := (v.keep (d 2)).trans (Deg.exchange ..)
  exact (w.keep (diag K n)).trans (Deg.exchange ..)

theorem rotate_front (A R : Tensor K) (V : Box) (n : ℕ) :
    Deg ((source A V n).prod R) (source (A.prod R) V n) := by
  let d := stocks K V
  have u := Deg.exchange A (d 0) R
  have v := (Deg.exchange (A.prod (d 0)) (d 1) R).trans (u.keep (d 1))
  have w := (Deg.exchange ((A.prod (d 0)).prod (d 1)) (d 2) R).trans (v.keep (d 2))
  exact (Deg.exchange ..).trans (w.keep (diag K n))

structure Stack (I : Type) where
  keys : List I
  distinct : keys.Nodup
  dots : I → Box
  count : I → ℕ

def Stack.item (U : Stack I) (F : I → Tensor K) (i : I) := source (F i) (U.dots i) (U.count i)
def Stack.full (U : Stack I) (F : I → Tensor K) := collect (U.keys.map (U.item F))

structure Group (s : ℕ) (I J : Type) where
  series : I → Series s
  H : I → Box
  L : I → Box
  keep : I → List Bool → Bool
  key : I × List Bool → J

namespace Group
variable (g : Group s I J) (U : Stack I) (V : Stack J)

def paths (i : I) := (g.series i).selected (g.keep i)
def branches (i : I) := (g.paths i).map fun w => (i,w)
def edges := U.keys.flatMap g.branches

theorem edge (i : I) (w : List Bool) :
    (i,w) ∈ g.edges U ↔ i ∈ U.keys ∧ w ∈ g.paths i := by
  simp [edges,branches]

def root (K : Type u) [Field K] (i : I) :=
  physical K ((g.series i).sizes 0) ((g.series i).output [])
def last (K : Type u) [Field K] (z : I × List Bool) :=
  physical K ((g.series z.1).sizes s) ((g.series z.1).output z.2)
def grow (z : I × List Bool) :=
  (g.series z.1).deliver (U.dots z.1) (g.H z.1) (g.L z.1) z.2
def number (z : I × List Bool) :=
  (g.series z.1).share (g.H z.1) (g.L z.1) (U.count z.1) z.2
def raw (R : I → Tensor K) (z : I × List Bool) :=
  source ((g.last K z).prod (R z.1)) (g.grow U z) (g.number U z)

theorem expand (F R : I → Tensor K)
    (start : ∀ i ∈ U.keys, Deg (F i) ((g.root K i).prod (R i))) :
    Deg (U.full F) (collect ((g.edges U).map (g.raw U R))) := by
  unfold Stack.full edges
  rw [List.map_flatMap]
  refine Deg.expand _ _ _ ?_
  intro i hi
  have first : Deg (U.item F i) (source ((g.root K i).prod (R i)) (U.dots i) (U.count i)) :=
    (trim (start i hi) (fun _ => le_rfl)).keep _
  have seed := (g.series i).stage (U.dots i) (g.H i) (g.L i) (U.count i) K (g.keep i)
  have f := first.trans ((rotate_back ..).trans ((seed.keep (R i)).trans (Deg.branchList ..)))
  refine f.trans ?_
  rw [branches,List.map_map,List.map_map]
  exact Deg.mapList _ _ _ (fun _ _ => rotate_front ..)

variable [DecidableEq J]
def total (j : J) := receive g.key (g.number U) (g.edges U) j

structure Ready (F R : I → Tensor K) (G : J → Tensor K) : Prop where
  begin : ∀ i ∈ U.keys, Deg (F i) ((g.root K i).prod (R i))
  finish : ∀ z ∈ g.edges U, g.key z ∈ V.keys →
    Deg ((g.last K z).prod (R z.1)) (G (g.key z))
  crop : ∀ z ∈ g.edges U, g.key z ∈ V.keys → ∀ i, V.dots (g.key z) i ≤ g.grow U z i
  pay : ∀ j ∈ V.keys, V.count j ≤ g.total U j

theorem transfer (F R : I → Tensor K) (G : J → Tensor K) (h : g.Ready U V F R G) :
    Deg (U.full F) (V.full G) := by
  let B := fun j => space (G j) (stocks K (V.dots j))
  have first := g.expand U F R h.begin
  have each (z) (e : z ∈ g.edges U) (k : g.key z ∈ V.keys) :
      Deg (g.raw U R z) ((B (g.key z)).prod (diag K (g.number U z))) :=
    (trim (h.finish z e k) (h.crop z e k)).keep _
  refine first.trans ((regroup _ _ _ _ V.distinct _ B each).trans ?_)
  exact Deg.mapList _ _ _ (fun j hj => (Deg.refl (B j)).weaken (h.pay j hj))

end Group
end ThinMatmul.Border
