import IntegerKernelPages
/-! A direct executable reader file. All emitted elements are signed
integers. Mapping literal embedding over the completed file reproduces
the original dense reader file, including the failure case. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ThinMatmul.IntegralAlgebra.Modular.IntegerPage
open LiveCap LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Pooled returned Pools)
open PackedBranch.Parallel (Flow)
open Recover (Recipe sequences)
variable {m n s H : ℕ} {jobs : List Job} {F G : Shapes s} {V : Dots}

private theorem crop_eq : returned = Inventory.target := by
  funext jobs H V
  exact (target_eq jobs H V).symm
attribute [local csimp] crop_eq

def file (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    Option (List Group) :=
  match hit : Inventory.select hm hn z q pos ok with
  | none => none
  | some c => some (run (sequences hm c.f) (fun r h =>
      (exact_recipes hn z q pos ok c hit r h).1))

theorem file_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    (file hm hn z q pos ok).map (List.map (openGroup m)) =
      Recover.generate hm hn z q pos ok := by
  rw [Recover.generate_eq,file]
  split
  · rename_i e; rw [e];rfl
  · rename_i c e; simp only [e,Option.map_some,run_eq]

theorem file_height (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x)
    {l : List Group} (done : file hm hn z q pos ok = some l) :
    ∀ g ∈ l, ∀ t ∈ g, t.1.Small (2^(n^29)) ∧ t.2.Small (2^(n^29)) := by
  rw [file] at done
  split at done
  · contradiction
  · rename_i c hit
    obtain rfl := Option.some.inj done
    exact run_height _ _ hn (fun r h => (exact_recipes hn z q pos ok c hit r h).2)

end ThinMatmul.IntegralAlgebra.Modular.IntegerPage
