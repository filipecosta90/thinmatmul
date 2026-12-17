import Adaptive
import LiveOpening
import RouteRows

/-! Degrees and serial tags of a flattened tuple. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
open MultiTensor (Tensor)
open PackedBranch.Parallel (product Atom Stack packX packY packZ)
variable {L : Type} [Lean.Grind.CommRing L] {k : ℕ}
    {T : Fin k → Tensor L} {R : Fin k → Type} {axis : Fin k → MultiState.Shape}
    {nums : Fin k → ℕ}

structure Names (A : Tensor L) (R : Type) where
  x : A.X → ℕ
  y : A.Y → ℕ
  z : A.Z → ℕ
  ty : A.Y → R
  tz : A.Z → R

structure AtomTags {A : Tensor L} {R : Type} {v : ℕ} {shape : MultiState.Shape}
    (g : Atom A v shape) (d : Names A R) (e : R ≃ Fin v) : Prop where
  x : ∀ i, g.x.degree i = d.x i
  y : ∀ i, g.y.degree i = d.y i ∧ g.y.tag i = e (d.ty i)
  z : ∀ i, g.z.degree i = d.z i ∧ g.z.tag i = e (d.tz i)

structure Tags (d : ∀ i, Names (T i) (R i))
    (g : Stack (product L k T) v axis) (e : ((i : Fin k) → R i) ≃ Fin v) : Prop where
  x : ∀ x, g.x.degree (packX k (T:=T) x) = fun i => (d i).x (x i)
  y : ∀ y, g.y.degree (packY k (T:=T) y) = (fun i => (d i).y (y i)) ∧
    g.y.tag (packY k (T:=T) y) = e (fun i => (d i).ty (y i))
  z : ∀ z, g.z.degree (packZ k (T:=T) z) = (fun i => (d i).z (z i)) ∧
    g.z.tag (packZ k (T:=T) z) = e (fun i => (d i).tz (z i))

theorem castTags {d : ∀ i, Names (T i) (R i)}
    (g : Stack (product L k T) v axis) (e : ((i : Fin k) → R i) ≃ Fin v)
    (eq : t = v) (ok : Tags d g e)
    (a : Stack (product L k T) t axis = Stack (product L k T) v axis)
    (b : (((i : Fin k) → R i) ≃ Fin t) = (((i : Fin k) → R i) ≃ Fin v)) :
    Tags d (Eq.mpr a g) (Eq.mpr b e) := by
  subst t
  exact ok

theorem castAtomTags {A : Tensor L} {R : Type} {v : ℕ} {d : Names A R}
    {shape other : MultiState.Shape} (g : Atom A v shape) {e : R ≃ Fin v}
    (eq : other = shape) (ok : AtomTags g d e) (a : Atom A v other = Atom A v shape) :
    AtomTags (Eq.mpr a g) d e := by
  subst other
  exact ok

theorem assembled_tags (g : ∀ i, Atom (T i) (nums i) (axis i))
    (d : ∀ i, Names (T i) (R i)) (e : ∀ i, R i ≃ Fin (nums i))
    (ok : ∀ i, AtomTags (g i) (d i) (e i)) :
    Tags d (Stack.assemble k g) (tuple k e) := by
  induction k with
  | zero =>
    rw [Stack.assemble,tuple]
    apply castTags
    · rw [List.ofFn_zero,List.prod_nil]
    · exact ⟨fun _ => funext (fun i => Fin.elim0 i),fun _ =>
        ⟨funext (fun i => Fin.elim0 i),rfl⟩,fun _ =>
        ⟨funext (fun i => Fin.elim0 i),rfl⟩⟩
  | succ k ih =>
    rw [Stack.assemble,tuple]
    apply castTags
    · rw [List.ofFn_succ,List.prod_cons]
    · have rest := ih (fun i => g i.succ) (fun i => d i.succ) (fun i => e i.succ)
        (fun i => ok i.succ)
      refine ⟨?_,?_,?_⟩
      · intro x
        exact funext (Fin.cases ((ok 0).x _) (fun i =>
          congrFun (rest.x (fun i => x i.succ)) i))
      · intro y
        have h := rest.y (fun i => y i.succ)
        exact ⟨funext (Fin.cases ((ok 0).y _).1 (fun i => congrFun h.1 i)),
          congrArg₂ Copies.combine ((ok 0).y _).2 h.2⟩
      · intro z
        have h := rest.z (fun i => z i.succ)
        exact ⟨funext (Fin.cases ((ok 0).z _).1 (fun i => congrFun h.1 i)),
          congrArg₂ Copies.combine ((ok 0).z _).2 h.2⟩

end
end ThinMatmul.LiveCap.Inventory
