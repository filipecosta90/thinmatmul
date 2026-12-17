import ThinMatmul.PackedRestrictionBranch

/-!
Sum the three leg maps over a common list of branches. The target
has a separate summand on each branch. Each leg reads only its own
summand index. Mixed triples of branches are accounted for explicitly.
-/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {T C : Tensor K} {I : Type} [DecidableEq I]

def superpose (s : List I) (m : I → Maps T C) : Maps T ((diag K s).prod C) where
  left x a := sumOn s fun i => delta x.1 i * (m i).left x.2 a
  right y b := sumOn s fun j => delta y.1 j * (m j).right y.2 b
  out z c := sumOn s fun k => delta z.1 k * (m k).out z.2 c

def Separates (s : List I) (m : I → Maps T C) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ x ∈ C.xs, ∀ y ∈ C.ys, ∀ z ∈ C.zs,
    T.form ((m i).left x) ((m j).right y) ((m k).out z) =
      (delta i j * delta i k) * C.coeff x y z

theorem superpose_valid (s : List I) (nd : s.Nodup) (m : I → Maps T C)
    (h : Separates s m) : (superpose s m).Valid := by
  intro x hx y hy z hz
  obtain ⟨i,xi⟩ := member hx
  obtain ⟨j,yj⟩ := member hy
  obtain ⟨k,zk⟩ := member hz
  have a : (superpose s m).left x = (m x.1).left x.2 :=
    funext fun u => pick s nd _ i (fun p => (m p).left x.2 u)
  have b : (superpose s m).right y = (m y.1).right y.2 :=
    funext fun u => pick s nd _ j (fun p => (m p).right y.2 u)
  have c : (superpose s m).out z = (m z.1).out z.2 :=
    funext fun u => pick s nd _ k (fun p => (m p).out z.2 u)
  rw [a,b,c]
  exact h _ i _ j _ k _ xi _ yj _ zk

def simultaneous (s : List I) (nd : s.Nodup) (m : I → Maps T C) (h : Separates s m) :
    Restriction T ((diag K s).prod C) :=
  ⟨superpose s m, superpose_valid s nd m h⟩

end ThinMatmul.PackedRestriction
