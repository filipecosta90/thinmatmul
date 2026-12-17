import BorderParallel

/-! Direct sums are separated by coordinates, with the two orders
equalized by multiplying the first leg by a monomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border
open Polynomial
universe u
variable {K : Type u} [Field K] {A B D E : Tensor K}
variable {I J U V : Type}

def Tensor.sum (A B : Tensor K) : Tensor K where
  L := A.L ⊕ B.L
  M := A.M ⊕ B.M
  R := A.R ⊕ B.R
  val
    | .inl x,.inl y,.inl z => A.val x y z
    | .inr x,.inr y,.inr z => B.val x y z
    | _,_,_ => 0

theorem Tensor.sum_form (A B : Tensor K)
    (f : (A.sum B).L → K[X]) (g : (A.sum B).M → K[X]) (h : (A.sum B).R → K[X]) :
    (A.sum B).form f g h =
    A.form (fun i => f (.inl i)) (fun j => g (.inl j)) (fun k => h (.inl k)) +
    B.form (fun i => f (.inr i)) (fun j => g (.inr j)) (fun k => h (.inr k)) := by
  unfold form sum
  dsimp only
  simp [Fintype.sum_sum_type]

def Maps.pad (f : Maps A B) (r : ℕ) : Maps A B where
  x i a := X^r * f.x i a
  y := f.y
  z := f.z

theorem Maps.padded {f : Maps A B} {r s : ℕ} (hf : f.valid r) (le : r ≤ s) :
    (f.pad (s-r)).valid s := by
  intro i j k
  have h := A.scale (X^(s-r)) 1 1 (f.x i) (f.y j) (f.z k)
  simp only [one_mul,mul_one] at h
  dsimp only [pad]
  rw [h]
  exact (hf i j k).bump le

def side (f : I → U → K[X]) (g : J → V → K[X]) : I ⊕ J → U ⊕ V → K[X]
  | .inl i,.inl j => f i j
  | .inr i,.inr j => g i j
  | _,_ => 0

theorem Maps.join {f : Maps A B} {g : Maps D E} {r : ℕ}
    (hf : f.valid r) (hg : g.valid r) :
    (⟨side f.x g.x,side f.y g.y,side f.z g.z⟩ : Maps (A.sum D) (B.sum E)).valid r := by
  rintro (x|x) (y|y) (z|z)
  all_goals
    dsimp only
    erw [Tensor.sum_form]
    dsimp only [side]
  · have z0 : D.form (fun _ => 0) (fun _ => 0) (fun _ => 0) = 0 := by simp [Tensor.form]
    rw [z0,add_zero]
    exact hf x y z
  all_goals
    first
    | have z0 : A.form (fun _ => 0) (fun _ => 0) (fun _ => 0) = 0 := by simp [Tensor.form]
      rw [z0,zero_add]
      exact hg x y z
    | simp only [Tensor.form,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
      exact Lead.zero

theorem Deg.sum (f : Deg A B) (g : Deg D E) : Deg (A.sum D) (B.sum E) := by
  obtain ⟨f,r,hf⟩ := f
  obtain ⟨g,s,hg⟩ := g
  exact ⟨_,max r s,Maps.join (Maps.padded hf (le_max_left ..)) (Maps.padded hg (le_max_right ..))⟩

def glue : (I × U) ⊕ (J × U) → (I ⊕ J) × U
  | .inl (i,u) => (.inl i,u)
  | .inr (j,u) => (.inr j,u)

theorem Deg.distrib (A B D : Tensor K) :
    Deg ((A.sum B).prod D) ((A.prod D).sum (B.prod D)) := by
  refine Deg.select glue glue glue ?_
  rintro (⟨_,_⟩|⟨_,_⟩) (⟨_,_⟩|⟨_,_⟩) (⟨_,_⟩|⟨_,_⟩) <;>
    first | rfl | exact zero_mul _

theorem Deg.branch {A B D : Tensor K} (f : Deg A (B.sum D)) (E : Tensor K) :
    Deg (A.prod E) ((B.prod E).sum (D.prod E)) := (f.keep E).trans (Deg.distrib ..)

theorem Deg.dropL (A B : Tensor K) : Deg (A.sum B) B :=
  Deg.select Sum.inr Sum.inr Sum.inr (fun _ _ _ => rfl)
theorem Deg.dropR (A B : Tensor K) : Deg (A.sum B) A :=
  Deg.select Sum.inl Sum.inl Sum.inl (fun _ _ _ => rfl)
end ThinMatmul.Border
