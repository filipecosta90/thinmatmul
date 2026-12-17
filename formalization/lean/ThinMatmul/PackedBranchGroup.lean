import ThinMatmul.PackedBranchAppend

/-!
# One group with a separate pooled return after every block

The common dot sizes are computed from batch counts. Their feasibility
can be checked using any actual padded history on each pair.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.PackedHistory (Policy)
open ThinMatmul.PackedRestriction (Tree)
universe u
variable {s H : Nat} {bs : List (List Job)} {V : Dots} {F G : Shapes s}

def batches (bs : List (List Job)) := bs.flatMap (fun l => l.map Job.batch)

noncomputable def finalDots (H : Nat) : List (List Job) → Dots → Dots
  | [],V => V
  | l::bs,V => finalDots H bs (returned l H V)

inductive Group (s H : Nat) : List (List Job) → Dots → Shapes s → Shapes s → Type
  | done {V : Dots} {F : Shapes s} : Group s H [] V F F
  | step {l : List Job} {bs : List (List Job)} {V : Dots} {F G J : Shapes s}
      (P : Plan s l F G) (x : Pools) (ok : Pooled l H V x)
      (tail : Group s H bs (returned l H V) G J) : Group s H (l::bs) V F J

namespace Group
noncomputable section
open scoped Classical

def policy : {bs : List (List Job)} → {V : Dots} → {F G : Shapes s} →
    Group s H bs V F G → Policy (Fin s) (batches bs)
  | _,_,_,_,.done => ()
  | _,_,_,_,.step P _ _ tail => extend (policy tail) P.policy

/-- A choice of coordinates for a physical block. A valid choice
gives every history a restriction, including the mixed zeroes.
This allows the maps on X to change when sharing reader indices. -/
structure Reader (K : Type u) [CommRing K] where
  block : ∀ {s H : Nat} {V : Dots} {F G : Shapes s} {l : List Job} {x : Pools},
    Plan s l F G → ∀ I : Nat, 0 < H → Pooled l H V x →
      Tree (l.map Job.batch) ((config I V F).tensor K) ((config I (returned l H V) G).tensor K)

def direct (K : Type u) [CommRing K] : Reader K where
  block P I pos ok := P.pool K I pos ok

def read (K : Type u) [CommRing K] (r : Reader K) (I : Nat) (pos : 0 < H) :
    {bs : List (List Job)} → {V : Dots} → {F G : Shapes s} →
    Group s H bs V F G → Tree (batches bs) ((config I V F).tensor K)
      ((config I (finalDots H bs V) G).tensor K)
  | _,_,_,_,.done => Tree.leaf (Restriction.pass (MultiState.Config.distinct _))
  | _,_,_,_,.step P _ ok tail =>
      append (r.block P I pos ok) (fun _ => read K r I pos tail)

def tree (K : Type u) [CommRing K] (I : Nat) (pos : 0 < H) (g : Group s H bs V F G) :=
  read K (direct K) I pos g

end
end Group
end ThinMatmul.PackedBranch
