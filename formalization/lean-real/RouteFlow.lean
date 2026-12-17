import RouteFrame
import RouteCanon

/-! A routed block with a prescribed choice of axes on each node
of the original plan. Dimension checks refer only to live copies.
Changing the root order is separate from changing dot axes. -/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch)
open PackedRestriction (Node Tree)
open Interpolate (Reorders)
universe u
variable {K : Type u} [CommRing K] {s I H : Nat} {j : Job} {A B C V W : Dots}
  {l : List Job} {F G : Shapes s}
noncomputable section
open scoped Classical

/-- Routing data require no assumptions about matrix entries or
off-diagonal vanishing. The output relabel at a leaf can enumerate
the surviving addresses in a history-dependent order. -/
inductive Flow (K : Type u) [CommRing K] (s : Nat) (W : Dots) :
    {l : List Job} → {F G : Shapes s} → Plan s l F G → Dots → Type u
  | done {V : Dots} {F G : Shapes s} {π : Fin s → Fin s} {perm : Reorders π}
      {eq : F = G ∘ π} (ret : Relabel V W) : Flow K s W (.done π perm eq) V
  | fork {j : Job} {V : Dots} {l : List Job} {G : Shapes s}
      {a : Layout s j} {tail : ∀ h, Plan s l (a.next h) G}
      (f : Frame K j V) (next : ∀ h, Flow K s W (tail h) (f.leave a h)) :
      Flow K s W (.fork a tail) V
  | sort {j : Job} {V : Dots} {l : List Job} {G : Shapes s}
      {a : Layout s j} {tail : Plan s l a.finish G}
      (f : Frame K j V) (next : ∀ h, Flow K s W tail (f.leave a h)) :
      Flow K s W (.sort a tail) V

namespace Flow

def compile (I : Nat) : {l : List Job} → {F G : Shapes s} → {P : Plan s l F G} →
    {V : Dots} → Flow K s W P V →
    Tree (l.map Job.batch) ((config I V F).tensor K) ((config I W G).tensor K)
  | _,_,_,_,_,@Flow.done _ _ _ _ _ _ _ π perm eq ret => Tree.leaf (ret.restrict K I perm eq)
  | _,_,_,_,_,@Flow.fork _ _ _ _ _ _ _ _ a _ f g =>
      Tree.branch (f.step I a) (fun h => compile I (g h))
  | _,_,_,_,_,@Flow.sort _ _ _ _ _ _ _ _ a _ f g =>
      Tree.branch (f.sorted I a) (fun h => compile I (g h))

abbrev Selector (K : Type u) [CommRing K] :=
  ∀ {s H : Nat} {V : Dots} {F G : Shapes s} {l : List Job} {x : Pools},
    (P : Plan s l F G) → 0 < H → Pooled l H V x → Option (Flow K s (returned l H V) P V)

def reader (select : Selector K) : Group.Reader K where
  block P I pos ok :=
    match select P pos ok with
    | none => P.pool K I pos ok
    | some f => f.compile I

theorem reader_block (select : Selector K) {x : Pools}
    (P : Plan s l F G) (I : Nat) (pos : 0 < H) (ok : Pooled l H V x)
    (f : Flow K s (returned l H V) P V) (picked : select P pos ok = some f) :
    (reader select).block P I pos ok = f.compile I := by
  simp only [reader,picked]

end Flow
end
end ThinMatmul.PackedBranch.Parallel
