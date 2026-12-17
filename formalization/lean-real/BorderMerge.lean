import BorderInterval

/-! Regroup independent copies, allowing different states to produce
different numbers of copies of the same subsequent state. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {A B D E : Tensor K} {I J : Type} {m n : ℕ}

theorem Deg.unassoc_sum (A B D : Tensor K) :
    Deg ((A.sum B).sum D) (A.sum (B.sum D)) := by
  refine Deg.select (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (Equiv.sumAssoc _ _ _).symm ?_
  rintro (_|(_|_)) (_|(_|_)) (_|(_|_)) <;> rfl

theorem Deg.fromList {l t : List (Tensor K)} (h : l.Perm t) : Deg (collect l) (collect t) := by
  induction h with
  | nil => exact Deg.refl _
  | cons a _ ih => exact (Deg.refl a).sum ih
  | swap a b l =>
    exact (Deg.assoc_sum ..).trans
      (((Deg.swap_sum ..).sum (Deg.refl (collect l))).trans (Deg.unassoc_sum ..))
  | trans _ _ l r => exact l.trans r

theorem Deg.mapList (l : List I) (f g : I → Tensor K)
    (h : ∀ i ∈ l, Deg (f i) (g i)) : Deg (collect (l.map f)) (collect (l.map g)) := by
  induction l with
  | nil => exact Deg.refl _
  | cons a l ih =>
    exact (h a (by simp)).sum (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem Deg.void (A : Tensor K) : Deg A (empty K) :=
  Deg.select Empty.elim Empty.elim Empty.elim (fun i => nomatch i)

theorem Deg.branchList (l : List (Tensor K)) (D : Tensor K) :
    Deg ((collect l).prod D) (collect (l.map (fun A => A.prod D))) := by
  induction l with
  | nil => exact Deg.void _
  | cons a l ih =>
    exact (Deg.distrib a (collect l) D).trans ((Deg.refl _).sum ih)

def unglue {I J U : Type} (t : (I ⊕ J) × U) : (I × U) ⊕ (J × U) :=
  match t.1 with
  | .inl i => .inl (i,t.2)
  | .inr j => .inr (j,t.2)

theorem Deg.undistrib (A B D : Tensor K) :
    Deg ((A.prod D).sum (B.prod D)) ((A.sum B).prod D) := by
  refine Deg.select unglue unglue unglue ?_
  rintro ⟨(_|_),_⟩ ⟨(_|_),_⟩ ⟨(_|_),_⟩ <;>
    first | rfl | exact (zero_mul _).symm

theorem Deg.join_sum (K : Type u) [Field K] (m n : ℕ) :
    Deg ((diag K m).sum (diag K n)) (diag K (m+n)) := by
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := Fintype.equivFinOfCardEq (by simp)
  refine Deg.select e.symm e.symm e.symm ?_
  intro i j k
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  obtain ⟨z,rfl⟩ := e.surjective k
  cases x <;> cases y <;> cases z <;> simp [Tensor.sum,diag]

theorem Deg.fuse (A : Tensor K) (m n : ℕ) :
    Deg ((A.prod (diag K m)).sum (A.prod (diag K n))) (A.prod (diag K (m+n))) := by
  refine ((Deg.swap ..).sum (Deg.swap ..)).trans ((Deg.undistrib ..).trans ?_)
  exact ((Deg.join_sum K m n).keep _).trans (Deg.swap ..)

theorem Deg.pool (l : List I) (f : I → Tensor K) (a : I → ℕ)
    (h : ∀ i ∈ l, Deg (f i) (A.prod (diag K (a i)))) :
    Deg (collect (l.map f)) (A.prod (diag K (l.map a).sum)) := by
  induction l with
  | nil =>
    refine Deg.select (fun i => i.2.elim0) (fun i => i.2.elim0) (fun i => i.2.elim0) ?_
    intro i
    exact i.2.elim0
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,collect]
    exact ((h i (by simp)).sum (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))).trans
      (Deg.fuse ..)

theorem Deg.expand (l : List I) (f : I → Tensor K) (g : I → List (Tensor K))
    (h : ∀ i ∈ l, Deg (f i) (collect (g i))) :
    Deg (collect (l.map f)) (collect (l.flatMap g)) := by
  induction l with
  | nil => exact Deg.refl _
  | cons i l ih =>
    rw [List.map_cons,List.flatMap_cons,collect]
    exact ((h i (by simp)).sum (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))).trans
      (Deg.flatten ..)

end ThinMatmul.Border
