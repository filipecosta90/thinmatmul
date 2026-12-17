import WindowCanonical
import WindowCompiled
import LiveMaterialize
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1340000
set_option maxRecDepth 5000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch (same_delta)
open VectorBranch.Routed (Room Ready Fits loc)
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
attribute [local instance high] wired
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}

variable {A D : Dots} {F G : Shapes s} {jobs : List Job} {bs : List (List Job)}
    {H : ℕ}

def relabel (p : Relabel A D) (I : ℕ) {π : Fin s → Fin s}
    (perm : Interpolate.Reorders π) (eq : F = G ∘ π) :
    Routing (p.restrict (K hm) I perm eq) := by
  have inj (i k : Fin 3) : Function.Injective (p.wire i k (I:=I) π) := by
    intro x y h
    simp only [Relabel.wire,Prod.mk.injEq,Relabel.send_same] at h
    refine Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 ?_))
    funext k
    obtain ⟨i,rfl⟩ := PackedBranch.onto perm k
    exact congrFun h.2.2.2 i
  simp only [Routing,Relabel.restrict,MultiTensor.route]
  exact ⟨Wire.make (p.wire 2 1 π) (fun _ => p.wire_mem _ _ eq MultiState.Shape.x)
      (fun _ _ _ _ e => inj 2 1 e) (fun _ _ => same_delta _ _),
    Wire.make (p.wire 0 2 π) (fun _ => p.wire_mem _ _ eq MultiState.Shape.y)
      (fun _ _ _ _ e => inj 0 2 e) (fun _ _ => same_delta _ _),
    Wire.make (p.wire 1 0 π) (fun _ => p.wire_mem _ _ eq MultiState.Shape.z)
      (fun _ _ _ _ e => inj 1 0 e) (fun _ _ => same_delta _ _)⟩

def step (f : Frame (K hm) j D) (I : ℕ) (a : PackedBranch.Layout s j)
    (small : ∀ i, Fits P B f.method (f.widths i)) :
    Oriented P B (f.step I a) := by
  let r : Routing (f.openAt.route (K hm) I a.start) :=
    relabel f.openAt I (π:=id) (by simp [Interpolate.Reorders]) rfl
  letI := dx (hm:=hm) (config I D a.start)
  letI := dy (hm:=hm) (config I D a.start)
  letI := dz (hm:=hm) (config I D a.start)
  let g := core f I a small
  have nd := MultiState.Config.distinct (K:=K hm) (config I f.entry a.start)
  exact ⟨g.1.prepend r.1 nd.1,g.2.1.prepend r.2.1 nd.2.1,g.2.2.prepend r.2.2 nd.2.2⟩

def compiled {jobs : List Job} {F G : Shapes s} {A : Dots} {p : Plan s jobs F G} (f : Flow (K hm) s D p A) (I : ℕ)
    (room : ∀ j ∈ jobs, Room n P j) (ok : Ready n f) (stable : ClockPlan.Stable p) :
    Compiled P (n^29) (f.compile I) := by
  match f with
  | .done ret =>
    rw [Flow.compile]
    exact Compiled.leaf (relabel ..)
  | @Flow.fork _ _ _ _ j V l G a tail f g =>
    letI := dx (hm:=hm) (config I V a.start)
    letI := dy (hm:=hm) (config I V a.start)
    letI := dz (hm:=hm) (config I V a.start)
    rw [Flow.compile]
    erw [Ready.eq_def] at ok
    exact Compiled.branch (step f I _ (fun i => loc (room _ List.mem_cons_self) (ok.1 i)))
      (fun h => compiled (g h) I (fun _ e => room _ (List.mem_cons_of_mem _ e)) (ok.2 h) (stable h))
      (fun _ => MultiState.Config.distinct _)
  | .sort .. => exact False.elim stable
end ThinMatmul.IntegralAlgebra.Recover
