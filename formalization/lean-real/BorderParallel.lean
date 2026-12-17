import BorderCalculus

/-! Parallel and sequential use of polynomial degenerations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border
open Polynomial
universe u
variable {K : Type u} [Field K]
variable {A B D E : Tensor K} {I J U V W Y : Type}

def Tensor.prod (A B : Tensor K) : Tensor K where
  L := A.L × B.L
  M := A.M × B.M
  R := A.R × B.R
  val x y z := A.val x.1 y.1 z.1 * B.val x.2 y.2 z.2

def pair (f : I → K[X]) (g : J → K[X]) (x : I × J) := f x.1 * g x.2

private theorem collect [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    [Fintype W] [Fintype Y] (f : I → J → U → K[X]) (g : V → W → Y → K[X]) :
    (∑ a, ∑ i, ∑ b, ∑ j, ∑ c, ∑ k, f a b c * g i j k) =
      (∑ a, ∑ b, ∑ c, f a b c) * (∑ i, ∑ j, ∑ k, g i j k) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.sum_mul,Finset.mul_sum]

theorem Tensor.prod_form (A B : Tensor K)
    (f : A.L → K[X]) (g : A.M → K[X]) (h : A.R → K[X])
    (p : B.L → K[X]) (q : B.M → K[X]) (r : B.R → K[X]) :
    (A.prod B).form (pair f p) (pair g q) (pair h r) = A.form f g h * B.form p q r := by
  unfold form
  unfold prod pair
  dsimp only
  simp_rw [Fintype.sum_prod_type,map_mul]
  apply Eq.trans _ (collect _ _)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Deg.prod (f : Deg A B) (g : Deg D E) : Deg (A.prod D) (B.prod E) := by
  obtain ⟨f,r,hf⟩ := f
  obtain ⟨g,s,hg⟩ := g
  refine ⟨⟨fun i => pair (f.x i.1) (g.x i.2),fun j => pair (f.y j.1) (g.y j.2),
    fun k => pair (f.z k.1) (g.z k.2)⟩,r+s,?_⟩
  intro i j k
  dsimp only
  rw [Tensor.prod_form]
  exact (hf _ _ _).mul (hg _ _ _)

theorem Deg.keep (f : Deg A B) (D : Tensor K) : Deg (A.prod D) (B.prod D) :=
  f.prod (Deg.refl _)

theorem Deg.swap (A B : Tensor K) : Deg (A.prod B) (B.prod A) :=
  Deg.select Prod.swap Prod.swap Prod.swap (fun _ _ _ => mul_comm _ _)

theorem Deg.assoc (A B D : Tensor K) :
    Deg ((A.prod B).prod D) (A.prod (B.prod D)) :=
  Deg.select (fun i => ((i.1,i.2.1),i.2.2)) (fun i => ((i.1,i.2.1),i.2.2))
    (fun i => ((i.1,i.2.1),i.2.2)) (fun _ _ _ => mul_assoc _ _ _)

theorem Deg.unassoc (A B D : Tensor K) :
    Deg (A.prod (B.prod D)) ((A.prod B).prod D) :=
  Deg.select (fun i => (i.1.1,i.1.2,i.2)) (fun i => (i.1.1,i.1.2,i.2))
    (fun i => (i.1.1,i.1.2,i.2)) (fun _ _ _ => (mul_assoc _ _ _).symm)

theorem Deg.exchange (A B D : Tensor K) :
    Deg ((A.prod B).prod D) ((A.prod D).prod B) :=
  (Deg.assoc ..).trans (((Deg.refl A).prod (Deg.swap B D)).trans (Deg.unassoc ..))

def Tensor.cycle (A : Tensor K) : Tensor K where
  L := A.M
  M := A.R
  R := A.L
  val x y z := A.val z x y

def Tensor.mirror (A : Tensor K) : Tensor K where
  L := A.L
  M := A.R
  R := A.M
  val x y z := A.val x z y

theorem Tensor.cycle_form (A : Tensor K) (f : A.L → K[X]) (g : A.M → K[X]) (h : A.R → K[X]) :
    A.cycle.form g h f = A.form f g h := by
  unfold form
  dsimp only [cycle]
  rw [Finset.sum_comm (f:=fun i j => ∑ k, C (A.val i j k) * (f i * g j * h k))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Tensor.mirror_form (A : Tensor K) (f : A.L → K[X]) (g : A.M → K[X]) (h : A.R → K[X]) :
    A.mirror.form f h g = A.form f g h := by
  unfold form
  dsimp only [mirror]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Deg.cycle (f : Deg A B) : Deg A.cycle B.cycle := by
  obtain ⟨f,r,h⟩ := f
  refine ⟨⟨f.y,f.z,f.x⟩,r,?_⟩
  intro x y z
  dsimp only
  rw [Tensor.cycle_form]
  exact h z x y

theorem Deg.mirror (f : Deg A B) : Deg A.mirror B.mirror := by
  obtain ⟨f,r,h⟩ := f
  refine ⟨⟨f.x,f.z,f.y⟩,r,?_⟩
  intro x y z
  dsimp only
  rw [Tensor.mirror_form]
  exact h x z y
end ThinMatmul.Border
