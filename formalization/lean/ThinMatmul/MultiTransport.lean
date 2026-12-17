import ThinMatmul.MultiPack

namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.BatchCanonical
universe u
variable {K : Type u} [CommRing K] {s l r I U V W : Nat}
noncomputable section
open scoped Classical

namespace Split
variable (π : Split s l r) (a : Block l) (b : Fin r → Shape)

@[simp] theorem backX (x : Held I l × Reader U W r) :
    π.separateX (π.combineX x) = x := by simp [separateX,combineX]
@[simp] theorem backY (y : Reader I V l × Held U r) :
    π.separateY (π.combineY y) = y := by simp [separateY,combineY]
@[simp] theorem backZ (z : Reader I V l × Held W r) :
    π.separateZ (π.combineZ z) = z := by simp [separateZ,combineZ]

def restore (I U V W : Nat) : Restriction (separated K I U V W a b)
    ((π.config I U V W a b).tensor K) :=
  ⟨_,route_valid (B := (π.config I U V W a b).tensor K) (separated_nd I U V W a b)
    π.separateX π.separateY π.separateZ (fun _ => (π.memX a b).mpr)
    (fun _ => (π.memY a b).mpr) (fun _ => (π.memZ a b).mpr)
    (fun x _ y _ z _ => π.same a b x y z)⟩

def isolate (I U V W : Nat) : Restriction ((π.config I U V W a b).tensor K)
    (separated K I U V W a b) := by
  refine ⟨_,route_valid (B := separated K I U V W a b)
    (Config.distinct (π.config I U V W a b)) π.combineX π.combineY π.combineZ ?_ ?_ ?_ ?_⟩
  · intro x hx
    apply (π.memX a b (K := K)).mp
    rw [π.backX x]
    exact hx
  · intro y hy
    apply (π.memY a b (K := K)).mp
    rw [π.backY y]
    exact hy
  · intro z hz
    apply (π.memZ a b (K := K)).mp
    rw [π.backZ z]
    exact hz
  · intro x _ y _ z _
    exact (π.same (K := K) a b (π.combineX x) (π.combineY y) (π.combineZ z)).symm.trans
      (by rw [π.backX x,π.backY y,π.backZ z])

def onBlock {J D : Nat} {a' : Block l}
    (f : Restriction (state K I V l a.x a.y a.z a.flip)
      (state K J D l a'.x a'.y a'.z a'.flip)) :
    Restriction ((π.config I U V W a b).tensor K) ((π.config J U D W a' b).tensor K) :=
  ((π.isolate a b I U V W).thenDo (f.keep (remaining_nd U W b))).thenDo
    (π.restore a' b J U D W)
end Split
end
end ThinMatmul.MultiState
