import ThinMatmul.MultiCompose
import ThinMatmul.PackedDigitCopies
import ThinMatmul.PanelBasics

/-! Parallel restrictions, permutation of legs and independent relabelings.
A relabeling may crop, duplicate or reorder the target coordinates. -/
namespace ThinMatmul.MultiTensor
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.PackedDigit
universe u
variable {I J : Type} {K : Type u} [CommRing K] {A B C D : Tensor K}

theorem member {l : List I} {m : List J} {p : I × J}
    (h : p ∈ cross l m) : p.1 ∈ l ∧ p.2 ∈ m := by
  obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj2,rfl⟩ := List.mem_map.mp hj
  exact ⟨hi,hj2⟩

theorem mem_pair {l : List I} {m : List J} {i : I} {j : J}
    (hi : i ∈ l) (hj : j ∈ m) : (i,j) ∈ cross l m :=
  List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩

theorem pair_sum (l : List I) (m : List J) (f : I × J → K) :
    sumOn (cross l m) f = sumOn l (fun x => sumOn m (fun y => f (x,y))) := by
  rw [cross,PowerFormula.sum_flat]
  simp only [PowerFormula.sum_map]

theorem separate (l : List I) (m : List J) (f : I → K) (g : J → K) :
    sumOn (cross l m) (fun p => f p.1 * g p.2) = sumOn l f * sumOn m g := by
  rw [pair_sum,sum_mul]
  simp only [sumOn_mul]

def Tensor.prod (A B : Tensor K) : Tensor K :=
  ⟨A.X × B.X,A.Y × B.Y,A.Z × B.Z,cross A.xs B.xs,cross A.ys B.ys,cross A.zs B.zs,
    fun x y z => A.coeff x.1 y.1 z.1 * B.coeff x.2 y.2 z.2⟩

def Maps.prod (f : Maps A B) (g : Maps C D) : Maps (A.prod C) (B.prod D) where
  left i x := f.left i.1 x.1 * g.left i.2 x.2
  right i x := f.right i.1 x.1 * g.right i.2 x.2
  out i x := f.out i.1 x.1 * g.out i.2 x.2

theorem Tensor.form_prod (A B : Tensor K) (l : A.X → K) (r : A.Y → K) (o : A.Z → K)
    (p : B.X → K) (q : B.Y → K) (s : B.Z → K) :
    (A.prod B).form (fun x => l x.1 * p x.2)
      (fun y => r y.1 * q y.2) (fun z => o z.1 * s z.2) =
    A.form l r o * B.form p q s := by
  unfold form
  rw [← separate]
  apply congr_sum
  intro x _
  rw [← separate]
  apply congr_sum
  intro y _
  rw [← separate]
  apply congr_sum
  intro z _
  change A.coeff x.1 y.1 z.1 * B.coeff x.2 y.2 z.2 * _ = _
  grind

theorem Maps.Valid.prod {f : Maps A B} {g : Maps C D}
    (hf : f.Valid) (hg : g.Valid) : (f.prod g).Valid := by
  intro i hi j hj k hk
  exact (Tensor.form_prod A C (f.left i.1) (f.right j.1) (f.out k.1)
    (g.left i.2) (g.right j.2) (g.out k.2)).trans
    (by rw [hf _ (member hi).1 _ (member hj).1 _ (member hk).1,
            hg _ (member hi).2 _ (member hj).2 _ (member hk).2]; rfl)

def delta [DecidableEq I] (i j : I) : K := if i = j then 1 else 0

theorem pick [DecidableEq I] (l : List I) (nd : l.Nodup) (i : I) (hi : i ∈ l)
    (f : I → K) :
    sumOn l (fun j => delta i j * f j) = f i := by
  refine Eq.trans ?_ ((Panel.total_delta l nd i (f i)).trans (ite_eq_left hi))
  apply congr_sum
  intro j _
  by_cases h : i = j <;> simp [delta,h,Semiring.one_mul,Semiring.zero_mul]

def Tensor.Distinct (A : Tensor K) : Prop :=
  A.xs.Nodup ∧ A.ys.Nodup ∧ A.zs.Nodup

theorem Tensor.Distinct.prod (a : A.Distinct) (b : B.Distinct) : (A.prod B).Distinct :=
  ⟨cross_nodup a.1 b.1,cross_nodup a.2.1 b.2.1,cross_nodup a.2.2 b.2.2⟩

theorem Tensor.one_entry [DecidableEq A.X] [DecidableEq A.Y] [DecidableEq A.Z]
    (ha : A.Distinct) (x : A.X) (hx : x ∈ A.xs)
    (y : A.Y) (hy : y ∈ A.ys) (z : A.Z) (hz : z ∈ A.zs) :
    A.form (delta x) (delta y) (delta z) = A.coeff x y z := by
  unfold form
  have hz' (i : A.X) (j : A.Y) :
      sumOn A.zs (fun k => A.coeff i j k * (delta x i * delta y j * delta z k)) =
        delta x i * (delta y j * A.coeff i j z) := by
    refine Eq.trans ?_ (pick _ ha.2.2 z hz (fun k => delta x i * (delta y j * A.coeff i j k)))
    exact congr_sum _ fun _ _ => by grind
  simp only [hz',sumOn_mul]
  refine Eq.trans ?_ (pick _ ha.1 x hx (fun i => A.coeff i y z))
  exact congr_sum _ fun i _ => congrArg (delta x i * ·) (pick _ ha.2.1 y hy (fun j => A.coeff i j z))

variable [DecidableEq A.X] [DecidableEq A.Y] [DecidableEq A.Z]

def route (A B : Tensor K) [DecidableEq A.X] [DecidableEq A.Y] [DecidableEq A.Z]
    (l : B.X → A.X) (r : B.Y → A.Y) (o : B.Z → A.Z) : Maps A B :=
  ⟨fun i => delta (l i),fun i => delta (r i),fun i => delta (o i)⟩

theorem route_valid (ha : A.Distinct) (l : B.X → A.X) (r : B.Y → A.Y) (o : B.Z → A.Z)
    (hl : ∀ i ∈ B.xs, l i ∈ A.xs) (hr : ∀ j ∈ B.ys, r j ∈ A.ys)
    (ho : ∀ k ∈ B.zs, o k ∈ A.zs)
    (same : ∀ i ∈ B.xs, ∀ j ∈ B.ys, ∀ k ∈ B.zs,
      A.coeff (l i) (r j) (o k) = B.coeff i j k) : (route A B l r o).Valid := by
  intro i hi j hj k hk
  exact (Tensor.one_entry ha _ (hl _ hi) _ (hr _ hj) _ (ho _ hk)).trans (same i hi j hj k hk)

theorem identity (ha : A.Distinct) : (route A A id id id).Valid :=
  route_valid ha id id id (fun _ h => h) (fun _ h => h) (fun _ h => h) (by intros; rfl)

end ThinMatmul.MultiTensor
