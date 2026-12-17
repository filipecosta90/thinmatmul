import BorderTiles
import BorderSchedule

/-! Connect the numerical three-dot states to matrix coordinates for
one or many copies. The output length of the surviving root may exceed
one, since its constant coefficient already suffices for extraction. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {A : Tensor K} {n r m s : ℕ}
def matrix (K : Type u) [Field K] (V : Box) :=
  multiplication K (V 1) (V 2) (V 0)

theorem combine (A : Tensor K) (V : Box) :
    Deg (A.prod (matrix K V)) (space A (stocks K V)) := by
  refine Deg.select
    (fun i => (i.1.1.1,i.1.2,i.2))
    (fun i => (i.1.1.1,i.2,i.1.1.2))
    (fun i => (i.1.1.1,i.1.2,i.1.1.2)) ?_
  rintro ⟨⟨⟨x,_⟩,i⟩,j⟩ ⟨⟨⟨y,k⟩,_⟩,p⟩ ⟨⟨⟨z,q⟩,t⟩,_⟩
  change Fin (V 0) at k q
  change Fin (V 1) at i t
  change Fin (V 2) at j p
  change _ = A.val x y z * (if k=q then 1 else 0) * (if t=i then 1 else 0) *
    (if j=p then 1 else 0)
  change A.val x y z * (if i=t ∧ j=p ∧ k=q then 1 else 0) = _
  split_ifs <;> simp <;> grind

def AtOne (A : Tensor K) := ∃ x y z, A.val x y z = 1

theorem take_matrix (V : Box) (n : ℕ) (h : AtOne A) :
    Deg (source A V n) ((matrix K V).prod (diag K n)) := by
  apply Deg.keep
  obtain ⟨x,y,z,h⟩ := h
  refine Deg.select
    (fun i => (((x,()),i.1),i.2))
    (fun j => (((y,j.2),()),j.1))
    (fun k => (((z,k.2),k.1),())) ?_
  rintro ⟨i,j⟩ ⟨p,k⟩ ⟨t,q⟩
  change A.val x y z * (if k=q then 1 else 0) * (if t=i then 1 else 0) *
    (if j=p then 1 else 0) = (if i=t ∧ j=p ∧ k=q then 1 else 0)
  rw [h]
  split_ifs <;> simp <;> grind

theorem constant (K : Type u) [Field K] (v : Box) (o : Fin 3)
    (pos : 0 < v (o+2)) : AtOne (physical K v o) := by
  let a := v (o+1)-1
  let b := v (o+2)
  have plain_one : AtOne (plain K a b) :=
    ⟨⟨0,by omega⟩,⟨0,pos⟩,⟨0,by unfold b;omega⟩,by simp⟩
  have rot {X : Tensor K} (h : AtOne X) : AtOne X.cycle := by
    obtain ⟨x,y,z,t⟩ := h
    exact ⟨y,z,x,t⟩
  unfold physical face
  split
  · exact plain_one
  split
  · exact rot (rot plain_one)
  · exact rot plain_one

theorem Ranked.start {V : Box} (root : Ranked m A) (dots : Ranked r (matrix K V)) (n : ℕ) :
    Ranked (m*r*n) (source A V n) :=
  ((root.prod dots).transfer (combine ..)).prod (Deg.refl (diag K n))

theorem Series.terms (S : Series s) {V : Box} (dots : Ranked r (matrix K V)) (H L : Box)
    (take : List Bool → Bool) :
    let o := S.output []
    let v := S.sizes 0
    Ranked ((v (o+2)+(v (o+1)-1))*r*volume (order H L))
      (collect ((S.policy K).bundle s V H L take)) :=
  ((physical_rank K (S.sizes 0) (S.output [])).start dots _).transfer
    (S.interval K V H L take).2

end ThinMatmul.Border
