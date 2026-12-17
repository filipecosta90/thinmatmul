import RouteStack
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical

namespace Test

def axes (π : MultiState.Split s l r) (a : MultiState.Block l) (rest : Fin r → Shape) (I U V W : Nat) :
    Rails (separated K I U V W a rest) ((π.config I U V W a rest).tensor K) where
  x := ⟨π.combineX,fun x y h =>
    (π.backX x).symm.trans ((congrArg π.separateX h).trans (π.backX y)),by
      intro x hx
      apply (π.memX a rest (K:=K)).mp
      rw [π.backX x]
      exact hx⟩
  y := ⟨π.combineY,fun x y h =>
    (π.backY x).symm.trans ((congrArg π.separateY h).trans (π.backY y)),by
      intro x hx
      apply (π.memY a rest (K:=K)).mp
      rw [π.backY x]
      exact hx⟩
  z := ⟨π.combineZ,fun x y h =>
    (π.backZ x).symm.trans ((congrArg π.separateZ h).trans (π.backZ y)),by
      intro x hx
      apply (π.memZ a rest (K:=K)).mp
      rw [π.backZ x]
      exact hx⟩

theorem isolate (π : MultiState.Split s l r) (a : MultiState.Block l) (rest : Fin r → Shape) (I U V W : Nat) :
    (axes π a rest I U V W).inward (π.isolate (K:=K) a rest I U V W).maps :=
  ⟨fun _ _ => same_delta _ _,fun _ _ => same_delta _ _,fun _ _ => same_delta _ _⟩

theorem restore (π : MultiState.Split s l r) (a : MultiState.Block l) (rest : Fin r → Shape) (I U V W : Nat) :
    (axes π a rest I U V W).outward (π.restore (K:=K) a rest I U V W).maps := by
  constructor
  · apply Rail.dep_of_inverse _ _ π.separateX
    · intro y
      change π.combineX (π.separateX y) = y
      simp [MultiState.Split.combineX,MultiState.Split.separateX]
    · exact fun _ _ => same_delta _ _
  constructor
  · apply Rail.dep_of_inverse _ _ π.separateY
    · intro y
      change π.combineY (π.separateY y) = y
      simp [MultiState.Split.combineY,MultiState.Split.separateY]
    · exact fun _ _ => same_delta _ _
  · apply Rail.dep_of_inverse _ _ π.separateZ
    · intro y
      change π.combineZ (π.separateZ y) = y
      simp [MultiState.Split.combineZ,MultiState.Split.separateZ]
    · exact fun _ _ => same_delta _ _

def mirror (G : Config s) : Rails ((G.tensor K).mirror) (G.reflect.tensor K) where
  x := ⟨MultiState.exchange,fun _ _ e => congrArg MultiState.exchange e,fun _ h => MultiState.exchange_mem h⟩
  y := ⟨MultiState.exchange,fun _ _ e => congrArg MultiState.exchange e,fun _ h => MultiState.exchange_mem h⟩
  z := ⟨MultiState.exchange,fun _ _ e => congrArg MultiState.exchange e,fun _ h => MultiState.exchange_mem h⟩

theorem swapIn (G : Config s) : (mirror G).inward (G.swapIn (K:=K)).maps :=
  ⟨fun _ _ => same_delta _ _,fun _ _ => same_delta _ _,fun _ _ => same_delta _ _⟩

theorem swapOut (G : Config s) : (mirror G).outward (G.swapOut (K:=K)).maps := by
  refine ⟨?_,?_,?_⟩ <;>
    exact Rail.dep_of_inverse _ _ MultiState.exchange (fun _ => rfl) (fun _ _ => same_delta _ _)

end Test
end
end ThinMatmul.PackedBranch.Parallel
