import TiltMeshBranch
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active History)
open PackedRestriction (Siblings Node Tree)
open PackedBranch
attribute [local instance high] wired
variable {m P B I Q V D s t d a b c r p n u v : ℕ} {hm : 0 < m}
    {w : Batch} {R : Type} [DecidableEq R]

namespace Direct
open Interpolate (Reorders)
variable {j : Job} {l : List Job} {F G : Shapes s} {H : ℕ} {V : Dots}

attribute [local csimp] ChainRows.Runtime.updates update

def one {x : Pools} (q : Plan s l F G) (I : ℕ) (pos : 0 < H) (ok : Pooled l H V x)
    (small : ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ P ∧ 2*(j.p+1) ≤ 2^B) :
    Compiled P B ((reader hm).block q I pos ok) := by
  letI := dx (hm:=hm) (config I V F)
  letI := dy (hm:=hm) (config I V F)
  letI := dz (hm:=hm) (config I V F)
  unfold reader trim
  apply Compiled.post
  · apply Compiled.prepend
    · exact compiled q I _ small
    · exact Routing.roots ..
    · exact MultiState.Config.distinct _
  · exact fun _ => Routing.roots ..
  · exact MultiState.Config.distinct _

def group {bs : List (List Job)} {A : Dots} {F G : Shapes s}
    (g : Group s H bs A F G) (pos : 0 < H) (I : ℕ)
    (room : ∀ l ∈ bs, ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ P ∧ 2*(j.p+1) ≤ 2^B) :
    Compiled P B (g.read (K hm) (reader hm) I pos) := by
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
    · exact one p I pos hp (room _ List.mem_cons_self)
    · exact fun _ => group tail pos I
        (fun l h => room l (List.mem_cons_of_mem _ h))
    · exact MultiState.Config.distinct _


end Direct
end ThinMatmul.IntegralAlgebra.Recover
