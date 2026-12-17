import WindowFamily
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch (same_delta)
open MultiTensor (member mem_pair)
open PackedBranch
open Interpolate (Labels Reorders)
open MultiState
open BatchCanonical (Held)
attribute [local instance high] wired
variable {m I D Q V U W s l t p a b c r : ℕ} {hm : 0 < m}

namespace Routing

def subMap {X Y : Type} {xs : List X} {ys : List Y}
    (j : Y → X) (ok : ∀ y ∈ ys, j y ∈ xs)
    (inj : ∀ u ∈ ys, ∀ v ∈ ys, j u = j v → u = v) :
    Wire xs ys (fun y => @MultiTensor.delta X (K hm) _ (fun a b => Classical.propDecidable (a=b)) (j y)) :=
  Wire.make j ok inj (fun _ _ => same_delta _ _)

def injMap {X Y : Type} {xs : List X} {ys : List Y}
    (j : Y → X) (ok : ∀ y ∈ ys, j y ∈ xs) (inj : Function.Injective j) :
    Wire xs ys (fun y => @MultiTensor.delta X (K hm) _ (fun a b => Classical.propDecidable (a=b)) (j y)) :=
  ⟨fun y => ⟨j y.1,ok _ y.2⟩,fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e)),
    fun _ _ => same_delta _ _⟩


variable {π : Fin s → Fin s}
open VectorBranch.Routing (exchange_inj wire_inj)
def isolate (δ : Split s l t) (f : MultiState.Block l) (g : Fin t → Shape) (I U V W : ℕ) :
    Routing (δ.isolate (K:=K hm) f g I U V W) := by
  refine ⟨injMap δ.combineX ?_ (Function.LeftInverse.injective δ.backX),
    injMap δ.combineY ?_ (Function.LeftInverse.injective δ.backY),
    injMap δ.combineZ ?_ (Function.LeftInverse.injective δ.backZ)⟩
  · intro x hx
    apply (δ.memX f g (K:=K hm)).mp
    erw [δ.backX x]; exact hx
  · intro y hy
    apply (δ.memY f g (K:=K hm)).mp
    erw [δ.backY y]; exact hy
  · intro z hz
    apply (δ.memZ f g (K:=K hm)).mp
    erw [δ.backZ z]; exact hz

def restore (δ : Split s l t) (f : MultiState.Block l) (g : Fin t → Shape) (I U V W : ℕ) :
    Routing (δ.restore (K:=K hm) f g I U V W) := by
  refine ⟨injMap δ.separateX (fun _ => (δ.memX f g).mpr) ?_,
    injMap δ.separateY (fun _ => (δ.memY f g).mpr) ?_,
    injMap δ.separateZ (fun _ => (δ.memZ f g).mpr) ?_⟩
  · exact Function.LeftInverse.injective (g:=δ.combineX) (fun x => by
      change Coord I U W s at x; simp [Split.combineX,Split.separateX])
  · exact Function.LeftInverse.injective (g:=δ.combineY) (fun y => by
      change Coord I V U s at y; simp [Split.combineY,Split.separateY])
  · exact Function.LeftInverse.injective (g:=δ.combineZ) (fun z => by
      change Coord I W V s at z; simp [Split.combineZ,Split.separateZ])

def swapIn (G : Config s) : Routing (G.swapIn (K:=K hm)) := by
  exact ⟨injMap exchange (fun _ h => exchange_mem h) exchange_inj,
    injMap exchange (fun _ h => exchange_mem h) exchange_inj,
    injMap exchange (fun _ h => exchange_mem h) exchange_inj⟩

def swapOut (G : Config s) : Routing (G.swapOut (K:=K hm)) := by
  exact ⟨injMap exchange (fun _ h => exchange_mem h) exchange_inj,
    injMap exchange (fun _ h => exchange_mem h) exchange_inj,
    injMap exchange (fun _ h => exchange_mem h) exchange_inj⟩

def roots {S T : PackedBranch.Dots} {F G : Shapes s} (I : ℕ) (fit : Fits T S)
    (perm : Reorders π) (eq : F = G ∘ π) :
    Routing (routeRoots (K hm) I fit perm eq) := by
  exact ⟨injMap (wire (fit 2) (fit 1) π) (fun _ => wire_mem _ _ eq Shape.x) (wire_inj _ _ perm),
    injMap (wire (fit 0) (fit 2) π) (fun _ => wire_mem _ _ eq Shape.y) (wire_inj _ _ perm),
    injMap (wire (fit 1) (fit 0) π) (fun _ => wire_mem _ _ eq Shape.z) (wire_inj _ _ perm)⟩

end Routing
end ThinMatmul.IntegralAlgebra.Recover

