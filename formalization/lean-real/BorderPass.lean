import BorderYield

/-! Buy a single polynomial root from the current diagonal, then
transfer the common cropped dot vector. A final scalar copy suffices. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace ThinMatmul.Border
open Grid
universe l
variable {K : Type l} [Field K] {B : ℕ} {v u : Box}

theorem buy {A : Tensor K} {r n init : ℕ} (h : Ranked r A)
    (room : r*n ≤ init) (R : Tensor K) (V : Box) :
    Deg (source R V init) (source (A.prod R) V n) := by
  let d := stocks K V
  let T := space R d
  have up : Deg (diag K init) (A.prod (diag K n)) :=
    (h.prod (Deg.refl (diag K n))).mono room
  have p : Deg (T.prod A) (space (A.prod R) d) :=
    (Deg.swap ..).trans ((Deg.unassoc ..).trans
      (((Deg.unassoc ..).trans ((Deg.unassoc ..).keep _)).keep _))
  exact ((Deg.refl T).prod up).trans ((Deg.unassoc ..).trans (p.keep _))

theorem March.pass (a : March v u) (R : Tensor K) (n n' init : ℕ) (j : Fin 3)
    (V W : Box) (pos : ∀ i, 0 < u i) (fund : ∀ i, 0 < V i)
    (ok : a.Fits B (seed V n) (fun _ => j))
    (terms : (v (j+2)+(v (j+1)-1))*n ≤ init)
    (bound : (n':ℝ)+a.length*cells B*a.peak ≤ gamma^a.length*n*a.ideal W 0 j (logs V)) :
    Deg (source R V init) (source R W n') := by
  obtain ⟨m,step,lower⟩ := a.returned R n j V W pos fund ok
  have room : n' ≤ m := by exact_mod_cast le_of_add_le_add_right (bound.trans lower)
  exact (buy (physical_rank K v j) terms R V).trans (step.trans ((Deg.refl _).weaken room))

theorem ordinary_rank (K : Type l) [Field K] (a b c : ℕ) :
    Ranked (c*a*b) (multiplication K a b c) := by
  classical
  let r : Fin (c*a*b) ≃ (Fin a × Fin b) × Fin c := (Fintype.equivFinOfCardEq (by
    simp;ring)).symm
  refine ExactTerms.ranked ⟨fun i k => if (r k).1 = i then 1 else 0,
    fun i k => if (r k).1.2 = i.1 ∧ (r k).2 = i.2 then 1 else 0,
    fun i k => if (r k).1.1 = i.1 ∧ (r k).2 = i.2 then 1 else 0,?_⟩
  rintro ⟨i,j⟩ ⟨x,y⟩ ⟨w,z⟩
  rw [← Equiv.sum_comp r.symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,Prod.mk.injEq,
    ite_and,ite_mul,zero_mul,one_mul]
  simp [multiplication,ite_and,eq_comm]
  split_ifs <;> simp_all

theorem scalar_start (K : Type l) [Field K] (V : Box) (n : ℕ) :
    Ranked (V 0*V 1*V 2*n) (source (diag K 1) V n) := by
  have id : Ranked 1 (diag K 1) := Deg.refl _
  simpa using id.start (V:=V) (ordinary_rank K (V 1) (V 2) (V 0)) n

theorem scalar_end (K : Type l) [Field K] (W : Box) {n : ℕ} (h : 0 < n) :
    Deg (source (diag K 1) W n) (multiplication K (W 1) (W 2) (W 0)) :=
  (take_matrix W n (diag_one K)).trans ((Deg.swap ..).trans
    (AtOne.leave (A:=diag K n) ⟨⟨0,h⟩,⟨0,h⟩,⟨0,h⟩,by simp⟩ _))

end ThinMatmul.Border
