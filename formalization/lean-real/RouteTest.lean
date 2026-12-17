import RouteUnpack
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

/-- The reindexing on the old side. An address dropped by a trim or
outside the scheduled rows has zero coefficient. -/
def read (l : List X) (j : X → Y) (y : Y) (f : X → K) :=
  if e : ∃ x ∈ l, j x = y then f e.choose else 0

theorem hit {l : List X} {j : X → Y} (inj : Function.Injective j)
    {x : X} (hx : x ∈ l) (f : X → K) :
    read l j (j x) f = f x := by
  have e : ∃ t ∈ l, j t = j x := ⟨x,hx,rfl⟩
  exact (dite_eq_left e).trans (congrArg f (inj e.choose_spec.2))

theorem miss {l : List X} {j : X → Y} {y : Y}
    (h : ¬ ∃ x ∈ l, j x = y) (f : X → K) : read l j y f = 0 :=
  dite_eq_right h

theorem reindex [DecidableEq Y] (l : List X) (nd : l.Nodup) (j : X → Y)
    (inj : Function.Injective j) (y : Y) (f : X → K) :
    sumOn l (fun x => f x * delta (j x) y) = read l j y f := by
  by_cases h : ∃ x ∈ l, j x = y
  · obtain ⟨x,hx,rfl⟩ := h
    rw [hit inj hx]
    refine Eq.trans ?_ (pick l nd x hx f)
    apply congr_sum
    intro t _
    have eq : j t = j x ↔ x = t := ⟨fun e => (inj e).symm,fun e => congrArg j e.symm⟩
    simp only [delta,eq]
    exact CommSemiring.mul_comm ..
  · rw [miss h]
    apply PackedRestriction.vanish
    intro x hx
    have ne : j x ≠ y := fun eq => h ⟨_,hx,eq⟩
    simp [delta,ne,Semiring.mul_zero]

theorem same_delta {d e : DecidableEq X} (x y : X) :
    @delta X K _ d x y = @delta X K _ e x y := by rw [Subsingleton.elim d e]

theorem emit (l : List X) (nd : l.Nodup) (j : X → Y)
    (inj : Function.Injective j) (y : Y) (g f : X → K)
    (at_row : ∀ x ∈ l, j x = y → ∀ t ∈ l, g t = delta x t)
    (off : (¬ ∃ x ∈ l, j x = y) → ∀ t ∈ l, g t = 0) :
    sumOn l (fun x => g x * f x) = read l j y f := by
  by_cases h : ∃ x ∈ l, j x = y
  · obtain ⟨x,hx,rfl⟩ := h
    rw [hit inj hx]
    refine Eq.trans ?_ (pick l nd x hx f)
    apply congr_sum
    intro t ht
    rw [at_row x hx rfl t ht]
  · rw [miss h]
    apply PackedRestriction.vanish
    intro t ht
    rw [off h t ht,Semiring.zero_mul]

def lift {X₁ X₂ Y₁ Y₂ : Type} (xs : List X₁) (ys : List Y₁)
    (src : X₁ → X₂) (dst : Y₁ → Y₂) (f : Y₁ → X₁ → K) (y : Y₂) (x : X₂) :=
  read ys dst y fun i => read xs src x (f i)

theorem lift_eq {X₁ X₂ Y₁ Y₂ : Type} {xs : List X₁} {ys : List Y₁}
    {src : X₁ → X₂} {dst : Y₁ → Y₂} {f : Y₁ → X₁ → K}
    (nx : xs.Nodup) (ny : ys.Nodup) (ix : Function.Injective src)
    (iy : Function.Injective dst) (g : X₁ → X₂ → K) (h : Y₂ → Y₁ → K)
    (wire : ∀ x t, g x t = delta (src x) t) (y : Y₂) (x : X₂)
    (at_row : ∀ t ∈ ys, dst t = y → ∀ z ∈ ys, h y z = delta t z)
    (off : (¬ ∃ t ∈ ys, dst t = y) → ∀ z ∈ ys, h y z = 0) :
    sumOn ys (fun i => h y i * sumOn xs (fun k => f i k * g k x)) =
      lift xs ys src dst f y x := by
  refine Eq.trans ?_ (emit ys ny dst iy y (h y) (fun i => read xs src x (f i)) at_row off)
  apply congr_sum
  intro i _
  rw [← reindex xs nx src ix x (f i)]
  exact congrArg (h y i * ·) (congr_sum xs (fun k _ => congrArg (f i k * ·) (wire k x)))

end Test
end
end ThinMatmul.PackedBranch.Parallel
