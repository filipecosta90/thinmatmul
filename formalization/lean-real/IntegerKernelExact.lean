import IntegerKernelActual
import WindowRecipe
/-! Track the checks already made by the executable selector. No further
size or structural hypotheses on the reader are required. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
namespace ThinMatmul.IntegralAlgebra.Modular
open LiveCap LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Pooled returned Pools)
open PackedBranch.Parallel (Flow)
open Recover (Recipe sequences)
variable {m n s H : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {rs : List Stamp} {ws : List (List Stamp)}

theorem attempt_exact (hn : 513 ≤ n) (a : RunClock.Config)
    (fuel : ℕ) (q : Plan s jobs F G)
    (x : Board s n ws.length (rs++ws.flatten) V)
    (v : Checked hm a W rs ws q x)
    (hit : attempt hm hn a W fuel rs ws q x = some v) :
    ∀ y ∈ sequences hm v.val, ExactMethod y.method ∧ y.job.p+1 ≤ n^2 := by
  induction fuel generalizing jobs F G V rs ws with
  | zero => simp [attempt] at hit
  | succ fuel ih =>
    cases rs with
    | nil =>
      cases ws with
      | nil =>
        cases q with
        | done =>
          rw [attempt] at hit
          split at hit
          · obtain rfl := Option.some.inj hit
            simp [sequences]
          · contradiction
        | fork | sort => simp [attempt] at hit
      | cons rs ws =>
        rw [attempt] at hit
        obtain ⟨q',e,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact ih _ _ q' e
    | cons e rs =>
      cases q with
      | done | sort => simp [attempt] at hit
      | fork l tail =>
        rw [attempt] at hit
        split at hit <;> [rename_i stamp; contradiction]
        split at hit <;> [rename_i small; contradiction]
        split at hit <;> [rename_i wide; contradiction]
        dsimp only at hit
        split at hit <;> [rename_i ok; contradiction]
        obtain rfl := Option.some.inj hit
        intro y hy
        simp only [sequences] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨(methodFor hm stamp).property.2,small⟩
        obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hy
        exact ih _ _ _ (Option.some_get (ok r)).symm _ hr

theorem exact_recipes (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x)
    (c : Flow.Crop (K hm) s (returned jobs H V) q V)
    (hit : Inventory.select hm hn z q pos ok = some c) :
    ∀ y ∈ sequences hm c.f, ExactMethod y.method ∧ y.job.p+1 ≤ n^2 := by
  simp only [Inventory.select,readCrop_eq] at hit
  split at hit
  · obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [attemptCrop] at h
    split at h
    · contradiction
    · unfold tryCut at h
      obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp h
      exact attempt_exact _ _ _ _ _ v e
  contradiction

end ThinMatmul.IntegralAlgebra.Modular
