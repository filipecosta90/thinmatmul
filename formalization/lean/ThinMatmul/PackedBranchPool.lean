import ThinMatmul.PackedBranchPlan

/-!
# The common crop from actual pooled histories

The ordered plan fixes the active counts at each size on each
dot. A pooled history with those counts may place arbitrary skipped
digits among them. Carry its quotient and all the skipped digits
as one untouched factor through the entire tree of restrictions.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.PackedPool
open ThinMatmul.PackedRestriction (Tree)
universe u
variable {s H : Nat} {jobs : List Job} {F G : Shapes s} {V : Dots}

noncomputable def Job.events (j : Job) (i : Fin 3) : PackedPool.History :=
  if i = j.batch.held then word j.p (prototype j.batch) else []

noncomputable def events (jobs : List Job) (i : Fin 3) := jobs.flatMap (fun j => j.events i)

theorem Job.events_spec (j : Job) (i : Fin 3) :
    Valid (j.events i) ∧ active (j.events i) = j.events i ∧
      PackedPool.input (j.events i) = j.before i ∧ PackedPool.output (j.events i) = j.after i := by
  by_cases h : i = j.batch.held
  · simp only [events,h,ite_true,before,after,place,word_input,word_output,
      (prototype_spec j.batch).2.1]
    refine ⟨word_valid _ _,?_,rfl,rfl⟩
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rfl
  · simp [events,h,before,after,place,units,Valid,active,PackedPool.input,PackedPool.output]

theorem events_spec (jobs : List Job) (i : Fin 3) :
    Valid (events jobs i) ∧ active (events jobs i) = events jobs i ∧
      PackedPool.input (events jobs i) = inputs jobs i ∧ PackedPool.output (events jobs i) = outputs jobs i := by
  induction jobs with
  | nil => exact ⟨by simp [events,Valid],rfl,rfl,rfl⟩
  | cons j l ih =>
    obtain ⟨valid,all,old,new⟩ := j.events_spec i
    obtain ⟨valid',all',old',new'⟩ := ih
    change Valid (j.events i ++ events l i) ∧ active (j.events i ++ events l i) = _ ∧
      PackedPool.input (j.events i ++ events l i) = _ ∧ PackedPool.output (j.events i ++ events l i) = _
    refine ⟨valid.join valid',?_,?_,?_⟩
    · unfold active at *
      rw [List.filter_append,all,all']
      rfl
    · rw [input_append,old,old']; rfl
    · rw [output_append,new,new']; rfl

abbrev Pools := Fin 3 → PackedPool.History

structure Pooled (jobs : List Job) (H : Nat) (V : Dots) (x : Pools) : Prop where
  valid : ∀ i, Valid (x i)
  counts : ∀ i, Same (events jobs i) (x i)
  room : ∀ i, H*PackedPool.input (x i) < V i

def carry (V : Dots) (x : Pools) : Dots := fun i => V i / PackedPool.input (x i) * skipped (x i)
noncomputable def returned (jobs : List Job) (H : Nat) (V : Dots) : Dots :=
  fun i => result H (V i) (events jobs i)

namespace Pooled
variable {x : Pools} (P : Pooled jobs H V x)
include P

theorem counts_exact (i : Fin 3) :
    PackedPool.input (x i) = skipped (x i) * inputs jobs i ∧
    PackedPool.output (x i) = skipped (x i) * outputs jobs i := by
  obtain ⟨_,all,old,new⟩ := events_spec jobs i
  obtain ⟨a,b⟩ := active_equal (P.counts i)
  rw [all,old] at a
  rw [all,new] at b
  rw [a,b]
  exact cancel_skips _

theorem room_exact : Fits (times (carry V x) (inputs jobs)) V := by
  intro i
  rw [times,carry,Nat.mul_assoc,← (P.counts_exact i).1]
  exact Nat.div_mul_le_self ..

theorem common (i : Fin 3) : returned jobs H V i = result H (V i) (x i) :=
  (independent H (V i) (events_spec jobs i).1 (P.valid i) (P.counts i)).2

theorem fit (pos : 0 < H) : Fits (returned jobs H V) (times (carry V x) (outputs jobs)) := by
  intro i
  rw [P.common,times,carry,Nat.mul_assoc,← (P.counts_exact i).2]
  obtain ⟨f,g⟩ := positive (P.valid i)
  exact crop_fits pos f g (P.room i)

theorem retained (pos : 2 ≤ H) (i : Fin 3) :
    (H-2)*(V i * PackedPool.output (x i)) < H*PackedPool.input (x i)*returned jobs H V i := by
  rw [P.common]
  obtain ⟨f,g⟩ := positive (P.valid i)
  exact (crop_bounds pos f g (P.room i)).1

end Pooled

noncomputable def Plan.pool (P : Plan s jobs F G) (K : Type u) [CommRing K] (I : Nat)
    {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    Tree (jobs.map Job.batch) ((config I V F).tensor K) ((config I (returned jobs H V) G).tensor K) :=
  P.crop K I (carry V x) ok.room_exact (ok.fit pos)

end ThinMatmul.PackedBranch
