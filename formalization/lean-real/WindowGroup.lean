import WindowStep
import SeedUpdates
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1340000
set_option maxRecDepth 5000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch (same_delta)
open VectorBranch.Routed (Room Ready)
open MultiTensor (Tensor Restriction delta)
open PackedBranch PackedBranch.Parallel
open LiveCap (AtBlock)
attribute [local instance high] wired
attribute [local csimp] ChainRows.Runtime.updates
variable {m P n s H : ℕ} {hm : 0 < m} {A : Dots} {F G : Shapes s} {jobs : List Job} {bs : List (List Job)}

theorem update : returned = LiveCap.Inventory.target := by
  funext l d V
  exact (LiveCap.Inventory.target_eq l d V).symm
attribute [local csimp] update

variable (pick : Flow.Crop.Selector (K hm))

def block {x : Pools} (p : Plan s jobs F G) (I : ℕ) (pos : 0 < H)
    (ok : Pooled jobs H A x)
    (chosen : ∃ c, pick p pos ok = some c ∧ Ready n c.f ∧ ClockPlan.Stable p)
    (room : ∀ j ∈ jobs, Room n P j) :
    Compiled P (n^29) ((Flow.Crop.reader pick).block p I pos ok) := by
  letI := dx (hm:=hm) (config I A F)
  letI := dy (hm:=hm) (config I A F)
  letI := dz (hm:=hm) (config I A F)
  match h : pick p pos ok with
  | none => exact False.elim (by obtain ⟨c,eq,_⟩ := chosen; rw [h] at eq; contradiction)
  | some c =>
    have good : Ready n c.f ∧ ClockPlan.Stable p := by
      obtain ⟨u,eq,z⟩ := chosen
      rw [h,Option.some.injEq] at eq
      exact eq.symm ▸ z
    rw [Flow.Crop.reader_block pick p I pos ok c h]
    apply Compiled.prepend
    · exact compiled c.f I room good.1 good.2
    · exact Routing.roots ..
    · exact MultiState.Config.distinct _

def group {bs : List (List Job)} {A : Dots} {F G : Shapes s}
    (g : Group s H bs A F G) (pos : 0 < H) (I : ℕ)
    (ok : ∀ {jobs : List Job} {F G : Shapes s} {x : Pools} {V : Dots}
      {before after : List (List Job)} (q : Plan s jobs F G) (hp : Pooled jobs H V x),
      AtBlock q hp g before after → ∃ c, pick q pos hp = some c ∧ Ready n c.f ∧ ClockPlan.Stable q)
    (room : ∀ l ∈ bs, ∀ j ∈ l, Room n P j) :
    Compiled P (n^29) (g.read (K hm) (Flow.Crop.reader pick) I pos) := by
  match g with
  | .done =>
    erw [Group.read]
    apply Compiled.leaf
    simp only [Routing,Restriction.pass,MultiTensor.route]
    exact ⟨Wire.make id (fun _ h => h) (fun _ _ _ _ e => e) (fun _ _ => same_delta _ _),
      Wire.make id (fun _ h => h) (fun _ _ _ _ e => e) (fun _ _ => same_delta _ _),
      Wire.make id (fun _ h => h) (fun _ _ _ _ e => e) (fun _ _ => same_delta _ _)⟩
  | @Group.step _ _ jobs bs V F G J p x hp tail =>
    letI := dx (hm:=hm) (config I V F)
    letI := dy (hm:=hm) (config I V F)
    letI := dz (hm:=hm) (config I V F)
    erw [Group.read]
    apply Compiled.append
    · exact block pick p I pos hp (ok p hp (.head tail)) (room _ List.mem_cons_self)
    · exact fun _ => group tail pos I (fun q u e => ok q u (.next p x hp tail e))
        (fun l h => room l (List.mem_cons_of_mem _ h))
    · exact MultiState.Config.distinct _

end ThinMatmul.IntegralAlgebra.Recover
