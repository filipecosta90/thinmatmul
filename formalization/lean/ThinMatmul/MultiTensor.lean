import ThinMatmul.PowerFormula

/-!
The three independent linear maps of a tensor restriction. Coordinates
are scheduled lists, allowing cropped tensors and dependent word shapes.
Only scheduled target coordinates enter the assertion of equality.
-/
namespace ThinMatmul.MultiTensor
open Lean.Grind ThinMatmul.ScanCircuit
universe u
variable {K : Type u}

structure Tensor (K : Type u) where
  X : Type
  Y : Type
  Z : Type
  xs : List X
  ys : List Y
  zs : List Z
  coeff : X → Y → Z → K

structure Maps (A B : Tensor K) where
  left : B.X → A.X → K
  right : B.Y → A.Y → K
  out : B.Z → A.Z → K

variable [CommRing K] {A B C : Tensor K}

def Tensor.form (A : Tensor K) (l : A.X → K) (r : A.Y → K) (o : A.Z → K) :=
  sumOn A.xs fun x => sumOn A.ys fun y => sumOn A.zs fun z =>
    A.coeff x y z * (l x * r y * o z)

def Maps.Valid (f : Maps A B) :=
  ∀ i ∈ B.xs, ∀ j ∈ B.ys, ∀ k ∈ B.zs,
    A.form (f.left i) (f.right j) (f.out k) = B.coeff i j k

def Maps.comp (f : Maps A B) (g : Maps B C) : Maps A C where
  left i x := sumOn B.xs (fun j => g.left i j * f.left j x)
  right i x := sumOn B.ys (fun j => g.right i j * f.right j x)
  out i x := sumOn B.zs (fun j => g.out i j * f.out j x)

end ThinMatmul.MultiTensor
