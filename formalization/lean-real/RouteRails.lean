import RouteTest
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
structure Rail (xs : List X) (ys : List Y) where
  move : X → Y
  inj : Function.Injective move
  mem : ∀ x ∈ xs, move x ∈ ys

structure Rails (A B : Tensor K) where
  x : Rail A.xs B.xs
  y : Rail A.ys B.ys
  z : Rail A.zs B.zs

def Rails.repack (p : Rails T A) (q : Rails D B) (m : Maps T D) : Maps A B where
  left := lift T.xs D.xs p.x.move q.x.move m.left
  right := lift T.ys D.ys p.y.move q.y.move m.right
  out := lift T.zs D.zs p.z.move q.z.move m.out

def Rail.dep {xs : List X} {ys : List Y} (j : Rail xs ys) (f : Y → X → K) :=
  (∀ x ∈ xs, ∀ t ∈ xs, f (j.move x) t = delta x t) ∧
  ∀ y, (¬ ∃ x ∈ xs, j.move x = y) → ∀ t ∈ xs, f y t = 0

def Rails.inward (p : Rails T A) (m : Maps A T) :=
  (∀ y x, m.left y x = delta (p.x.move y) x) ∧ (∀ y x, m.right y x = delta (p.y.move y) x) ∧
    (∀ y x, m.out y x = delta (p.z.move y) x)

def Rails.outward (p : Rails D B) (m : Maps D B) :=
  p.x.dep m.left ∧ p.y.dep m.right ∧ p.z.dep m.out

theorem Rail.dep_of_inverse {xs : List X} {ys : List Y} (j : Rail xs ys)
    (g : Y → X → K) (undo : Y → X) (back : ∀ y, j.move (undo y) = y)
    (eq : ∀ y t, g y t = delta (undo y) t) : j.dep g := by
  refine ⟨fun x _ t _ => ?_,fun y h t ht => ?_⟩
  · rw [eq,j.inj (back (j.move x))]
  · have ne : undo y ≠ t := by
      intro e
      subst t
      exact h ⟨_,ht,back y⟩
    rw [eq,delta,ite_eq_right ne]

omit [CommRing K] in
theorem maps_ext {x y : Maps A B} (a : x.left = y.left) (b : x.right = y.right)
    (c : x.out = y.out) : x = y := by cases x; cases y; simp_all

theorem Rails.repack_eq (p : Rails T A) (q : Rails D B)
    (nd : T.Distinct) (ne : D.Distinct)
    {g : Maps A T} {h : Maps D B} (ig : p.inward g) (ih : q.outward h) (m : Maps T D) :
    (g.comp m).comp h = p.repack q m := by
  apply maps_ext
  · funext v u
    exact lift_eq (f:=m.left) nd.1 ne.1 p.x.inj q.x.inj g.left h.left ig.1 v u
      (by rintro t ht rfl; exact ih.1.1 t ht)
      (ih.1.2 v)
  · funext v u
    exact lift_eq (f:=m.right) nd.2.1 ne.2.1 p.y.inj q.y.inj g.right h.right ig.2.1 v u
      (by rintro t ht rfl; exact ih.2.1.1 t ht)
      (ih.2.1.2 v)
  · funext v u
    exact lift_eq (f:=m.out) nd.2.2 ne.2.2 p.z.inj q.z.inj g.out h.out ig.2.2 v u
      (by rintro t ht rfl; exact ih.2.2.1 t ht)
      (ih.2.2.2 v)

end Test
end
end ThinMatmul.PackedBranch.Parallel
