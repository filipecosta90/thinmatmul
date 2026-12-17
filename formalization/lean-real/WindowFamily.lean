import WindowRanked
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open MultiTensor (Tensor Restriction delta)
open PackedBranch PackedBranch.Parallel
attribute [local instance high] wired
variable {m P B d : ℕ} {hm : 0 < m} {R : Type} {t : Batch}

abbrev Routing {T D : Tensor (K hm)} (f : Restriction T D) :=
  Wire T.xs D.xs f.maps.left × Wire T.ys D.ys f.maps.right × Wire T.zs D.zs f.maps.out

variable {w : Batch} {T U C : Tensor (K hm)} {D E : Rank w → Tensor (K hm)}

abbrev Family (P B d : ℕ) (f : Siblings T D) :=
  Spread P B d True T.xs (fun i => (D i).xs) (fun i => (f.step i).maps.left) ×
  Spread P B d False T.ys (fun i => (D i).ys) (fun i => (f.step i).maps.right) ×
  Spread P B d False T.zs (fun i => (D i).zs) (fun i => (f.step i).maps.out)

namespace Family
variable {f : Siblings T D}

@[macro_inline] def prepend [DecidableEq U.X] [DecidableEq U.Y] [DecidableEq U.Z] (c : Family P B d f) {g : Restriction U T}
    (r : Routing g) (nd : T.Distinct) : Family P B d (f.prepend g) :=
  ⟨c.1.prepend r.1 nd.1,c.2.1.prepend r.2.1 nd.2.1,c.2.2.prepend r.2.2 nd.2.2⟩

@[macro_inline] def post (c : Family P B d f) {g : ∀ i, Restriction (D i) (E i)}
    (r : ∀ i, Routing (g i)) (nd : ∀ i, (D i).Distinct) : Family P B d (f.post g) :=
  ⟨c.1.post (fun i => (r i).1) (fun i => (nd i).1),
    c.2.1.post (fun i => (r i).2.1) (fun i => (nd i).2.1),
    c.2.2.post (fun i => (r i).2.2) (fun i => (nd i).2.2)⟩

@[macro_inline] def keep (c : Family P B d f) [DecidableEq C.X] [DecidableEq C.Y] [DecidableEq C.Z]
    (nd : C.Distinct) : Family P B d (f.keep nd) :=
  ⟨c.1.keep C.xs,c.2.1.keep C.ys,c.2.2.keep C.zs⟩

end Family

@[macro_inline] def family [DecidableEq R] (A : Active R t)
    {T : Fin t.s → Tensor (K hm)} {D : Fin t.s → Bool → Tensor (K hm)}
    (f : ∀ i, Parallel.Fork (T i) (D i)) (c : Together P B t.s (batch t.s f))
    (ax : ∀ x, x ∈ (product (K hm) t.s T).xs)
    (ay : ∀ y, y ∈ (product (K hm) t.s T).ys)
    (az : ∀ z, z ∈ (product (K hm) t.s T).zs) : Family P B t.s (ranked A f) := by
  have inj : Function.Injective (Parallel.Split.bits A) := by
    intro x y e
    by_contra ne
    obtain ⟨i,a,b⟩ := Parallel.Split.mismatch A x y ne
    rw [e,b] at a
    contradiction
  refine ⟨joint_held (F:=fun i => (batch _ f (Parallel.Split.bits A i)).maps.left) ax
    (fun i => c.x _),?_,?_⟩
  · exact joint_read (F:=fun q => (batch _ f q).maps.right)
      (ys:=fun q => (outcome D q).ys) ay inj c.y
  · exact joint_read (F:=fun q => (batch _ f q).maps.out)
      (ys:=fun q => (outcome D q).zs) az inj c.z

end ThinMatmul.IntegralAlgebra.Recover
