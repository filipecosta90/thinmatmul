import ThinMatmul.PackedBranchOrient

/-!
# One scheduled split and the roots it acts on

A job fixes the dimensions and counts. The layout records the
actual active positions at a node of the history. It does not
contain any linear maps. The rank selects an exchange subset of
these positions, keeping the root order fixed in the children.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open ThinMatmul.PackedHistory (Batch Rank Active)
open ThinMatmul.PackedRestriction (Node)
universe u
variable {s t : Nat}

structure Job where
  batch : Batch
  sw : Bool
  p : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
  size : (p+1)*r = b+c+a

def times (U V : Dots) : Dots := fun i => U i * V i
def units : Dots := fun _ => 1

namespace Job
variable (j : Job)

def entry := (j.p+1)^j.batch.s
def exit := (j.p+2)^(j.batch.s-j.batch.k)
def before := place j.batch units j.entry
def after := place j.batch units j.exit

theorem times_before (V : Dots) :
    times V j.before = place j.batch V (V j.batch.held*j.entry) := by
  funext i
  by_cases h : i = j.batch.held <;> simp [times,before,place,units,h]

theorem times_after (V : Dots) :
    times V j.after = place j.batch V (V j.batch.held*j.exit) := by
  funext i
  by_cases h : i = j.batch.held <;> simp [times,after,place,units,h]

end Job

structure Layout (s : Nat) (j : Job) where
  t : Nat
  split : Split s j.batch.s t
  rest : Shapes t

namespace Layout
variable {j : Job} (a : Layout s j)

def position (i : Fin j.batch.s) := a.split.pos (.inl i)

theorem position_injective : Function.Injective a.position := by
  intro i k h
  have e := congrArg a.split.read h
  unfold position at e
  rw [a.split.at_pos,a.split.at_pos] at e
  exact Sum.inl.inj e

def active : Active (Fin s) j.batch where
  roots := (List.finRange j.batch.s).map a.position
  distinct := List.Pairwise.map _ (fun _ _ ne e => ne (a.position_injective e))
    (List.nodup_finRange _)
  size := by simp

theorem root_eq (i : Fin j.batch.s) : a.active.root i = a.position i := by
  simp [PackedHistory.Active.root,active]

def axes (f : MultiState.Block j.batch.s) :=
  global j.batch j.sw (a.split.join f.active a.rest)

def start := a.axes (parent j.batch.s j.a j.b j.r)

def next (h : Rank j.batch) := a.axes (child j.a j.b j.c (a.active.labels h))

noncomputable def finish := a.axes (child j.a j.b j.c (prototype j.batch))

private theorem place_axes (I : Nat) (V : Dots) (q : Nat) (f : MultiState.Block j.batch.s) :
    orient j.batch.held j.sw (a.split.config I (dotU j.batch j.sw V) q
      (dotW j.batch j.sw V) f a.rest) = config I (place j.batch V q) (a.axes f) :=
  placed j.batch j.sw I V q _

noncomputable section

def node (K : Type u) [CommRing K] (I : Nat) (V : Dots) :
    Node ((config I (times V j.before) a.start).tensor K)
      (fun h => (config I (times V j.after) (a.next h)).tensor K) := by
  let Q := V j.batch.held
  let g := unsorted (BinarySplit.laws K j.size) a.active
    (Nat.le_refl (Q*j.entry)) (Nat.le_refl (Q*j.exit)) I
    (dotU j.batch j.sw V) (dotW j.batch j.sw V) a.split a.rest
  have e := orientNode j.sw g
  simp only [place_axes] at e
  rw [j.times_before,j.times_after]
  exact e

def sortedNode (K : Type u) [CommRing K] (I : Nat) (V : Dots) :
    Node ((config I (times V j.before) a.start).tensor K)
      (fun _ : Rank j.batch => (config I (times V j.after) a.finish).tensor K) := by
  let Q := V j.batch.held
  let g := sortedStep (BinarySplit.laws K j.size) a.active
    (Nat.le_refl (Q*j.entry)) (Nat.le_refl (Q*j.exit)) I
    (dotU j.batch j.sw V) (dotW j.batch j.sw V) a.split a.rest
  have e := orientNode j.sw g
  simp only [place_axes] at e
  rw [j.times_before,j.times_after]
  exact e

end
end Layout
end ThinMatmul.PackedBranch
