import BorderPosition

/-! Put the three integer copy indices into the convolution banks,
and collect the three surviving indices at the end. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {A B D E : Tensor K} {a b n : ℕ}

def volume (H : Box) := H 0 * H 1 * H 2
def returns (W H L : Box) : Box := fun i => L i * (W i / H i)
def order (H L : Box) : Box := fun i => H i + L i - 1

def stocks (K : Type u) [Field K] (V : Box) (i : Fin 3) := face i (dot K (V i))
def source (A : Tensor K) (V : Box) (n : ℕ) := (space A (stocks K V)).prod (diag K n)

theorem Deg.rearrange (A B D E : Tensor K) :
    Deg ((A.prod B).prod (D.prod E)) ((A.prod D).prod (B.prod E)) :=
  (Deg.unassoc ..).trans (((Deg.exchange ..).keep _).trans (Deg.assoc ..))

theorem Deg.split_count (K : Type u) [Field K] (a b : ℕ) :
    Deg ((diag K a).prod (diag K b)) (diag K (a*b)) := by
  let e := divmod a b
  refine Deg.select e e e ?_
  intro i j k
  have eq (u v : Fin (a*b)) : u = v ↔
      (e u).1 = (e v).1 ∧ (e u).2 = (e v).2 := by
    rw [← Prod.ext_iff,e.apply_eq_iff_eq]
  simp only [Tensor.prod,diag,eq]
  split_ifs <;> simp <;> grind

theorem Deg.join_counts (A B : Tensor K) (a b : ℕ) :
    Deg ((A.prod (diag K a)).prod (B.prod (diag K b)))
      ((A.prod B).prod (diag K (a*b))) :=
  (Deg.rearrange ..).trans ((Deg.refl _).prod (Deg.split_count ..))

theorem Deg.part_counts (A B : Tensor K) (a b : ℕ) :
    Deg ((A.prod B).prod (diag K (a*b)))
      ((A.prod (diag K a)).prod (B.prod (diag K b))) :=
  ((Deg.refl _).prod (diag_prod K a b)).trans (Deg.rearrange ..)

theorem Deg.parallel {U V : Fin 3 → Tensor K} (h : ∀ i, Deg (U i) (V i)) :
    Deg (space A U) (space A V) :=
  (((Deg.refl A).prod (h 0)).prod (h 1)).prod (h 2)

theorem Deg.gather (A : Tensor K) (U : Fin 3 → Tensor K) (Q : Box) :
    Deg (space A (fun i => (U i).prod (diag K (Q i))))
      ((space A U).prod (diag K (volume Q))) := by
  have f := (Deg.unassoc A (U 0) (diag K (Q 0))).keep ((U 1).prod (diag K (Q 1)))
  exact ((f.trans (Deg.join_counts ..)).keep _).trans (Deg.join_counts ..)

theorem Deg.scatter (A : Tensor K) (U : Fin 3 → Tensor K) (Q : Box) :
    Deg ((space A U).prod (diag K (volume Q)))
      (space A (fun i => (U i).prod (diag K (Q i)))) := by
  have f := (Deg.assoc A (U 0) (diag K (Q 0))).keep ((U 1).prod (diag K (Q 1)))
  exact (Deg.part_counts ..).trans (((Deg.part_counts ..).trans f).keep _)

theorem setup (A : Tensor K) (V H L : Box) :
    Deg (source A V (volume (order H L))) (staged A V H L) := by
  refine (Deg.scatter ..).trans (Deg.parallel ?_)
  intro i
  have h := convolution_rank K (H i) (L i)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact (Deg.refl _).prod h
  · exact (Deg.refl _).prod h.cycle.cycle
  · exact (Deg.refl _).prod h.cycle

theorem leaf (A : Tensor K) (W H L : Box) :
    Deg (staged A W H L) (source A (returns W H L) (volume H)) := by
  refine Deg.trans (Deg.parallel ?_) (Deg.gather ..)
  intro i
  have h := (separate K (W i) (H i) (L i)).trans (Deg.swap ..)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h
  · exact h.cycle.cycle.trans ((Deg.refl (stocks K (returns W H L) 1)).prod
      (Deg.cycle (Deg.cycle (diag_cycle K (H 1)))))
  · have f : Deg (diag K (H 2)).cycle (diag K (H 2)) :=
      (Deg.cycle (diag_cycle K (H 2))).trans (Deg.cycle (Deg.cycle (diag_cycle K (H 2))))
    exact h.cycle.trans ((Deg.refl (stocks K (returns W H L) 2)).prod f)
end ThinMatmul.Border
