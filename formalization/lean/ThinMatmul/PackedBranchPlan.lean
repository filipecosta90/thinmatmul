import ThinMatmul.PackedBranchCrop

/-!
# Composing the adaptive splits in a block

A plan contains only integer sizes, root positions and permutations.
The choice at a node determines the rest of the plan. All later
branches have the same prescribed batch counts. Reserve every
active input digit in advance, keep all other coordinates unchanged
during a split and return the full product of output digits.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.PackedHistory (Batch Rank Policy)
open ThinMatmul.PackedRestriction (Tree)
open ThinMatmul.Interpolate (Reorders)
universe u
variable {s : Nat} {jobs : List Job} {F G : Shapes s}

def inputs (jobs : List Job) : Dots := fun i => (jobs.map (fun j => j.before i)).prod
def outputs (jobs : List Job) : Dots := fun i => (jobs.map (fun j => j.after i)).prod

theorem input_step (V : Dots) (j : Job) (l : List Job) :
    times V (inputs (j::l)) = times (times V (inputs l)) j.before := by
  funext i
  simp only [inputs,times,List.map_cons,List.prod_cons]
  ac_rfl

theorem output_step (V : Dots) (j : Job) (l : List Job) :
    times V (outputs (j::l)) = times (times V j.after) (outputs l) := by
  funext i
  simp only [outputs,times,List.map_cons,List.prod_cons]
  ac_rfl

theorem shift_step (V : Dots) (j : Job) (l : List Job) :
    times (times V j.after) (inputs l) = times (times V (inputs l)) j.after := by
  funext i
  unfold times
  ac_rfl

inductive Plan (s : Nat) : List Job → Shapes s → Shapes s → Type
  | done {F G : Shapes s} (π : Fin s → Fin s) (perm : Reorders π) (eq : F = G ∘ π) :
      Plan s [] F G
  | fork {j : Job} {l : List Job} {G : Shapes s} (a : Layout s j)
      (tail : ∀ h, Plan s l (a.next h) G) : Plan s (j::l) a.start G
  | sort {j : Job} {l : List Job} {G : Shapes s} (a : Layout s j)
      (tail : Plan s l a.finish G) : Plan s (j::l) a.start G

noncomputable section
open scoped Classical

namespace Plan

def policy : {jobs : List Job} → {F G : Shapes s} → Plan s jobs F G →
    Policy (Fin s) (jobs.map Job.batch)
  | _,_,_,.done _ _ _ => ()
  | _,_,_,@Plan.fork _ j _ _ a tail =>
      (a.active,fun y =>
        if h : ∃ i, a.active.exchange i = y then policy (tail h.choose)
        else policy (tail ⟨0,PackedHistory.bin_pos j.batch.fit⟩))
  | _,_,_,.sort a tail => (a.active,fun _ => policy tail)

/-- Only the leaf sorts factors in the fixed-position variant. A
separate sorted constructor is available for equivalent schedules
which choose to reorder the subset after each batch. -/
def tree (K : Type u) [CommRing K] (I : Nat) :
    {jobs : List Job} → {F G : Shapes s} → Plan s jobs F G → (V : Dots) →
    Tree (jobs.map Job.batch) ((config I (times V (inputs jobs)) F).tensor K)
      ((config I (times V (outputs jobs)) G).tensor K)
  | _,_,_,.done π perm eq,V => Tree.leaf (routeRoots K I (Fits.refl _) perm eq)
  | _,_,_,@Plan.fork _ j l G a tail,V => by
      rw [input_step,output_step]
      apply Tree.branch (a.node K I (times V (inputs l)))
      intro h
      have t := tree K I (tail h) (times V j.after)
      rw [shift_step] at t
      exact t
  | _,_,_,@Plan.sort _ j l G a tail,V => by
      rw [input_step,output_step]
      apply Tree.branch (a.sortedNode K I (times V (inputs l)))
      intro _
      have t := tree K I tail (times V j.after)
      rw [shift_step] at t
      exact t

def crop (P : Plan s jobs F G) (K : Type u) [CommRing K] (I : Nat) (V : Dots)
    {A B : Dots} (room : Fits (times V (inputs jobs)) A)
    (fit : Fits B (times V (outputs jobs))) :
    Tree (jobs.map Job.batch) ((config I A F).tensor K) ((config I B G).tensor K) :=
  ((P.tree K I V).prepend (trim K I F room)).post (fun _ => trim K I G fit)

end Plan
end
end ThinMatmul.PackedBranch
