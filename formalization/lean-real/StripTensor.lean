import StripAPI

/-! Merge strips by using the same right input in both summands.
Each summand keeps its own left input and output coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border.Strip
open Polynomial
open scoped Classical
universe u
variable {K : Type u} [Field K]

def entry (A B : Tensor K) : A.L ⊕ B.L → A.M → B.M → A.R ⊕ B.R → K
  | .inl i, j, _, .inl o => A.val i j o
  | .inr i, _, j, .inr o => B.val i j o
  | _, _, _, _ => 0

theorem shared (A B D : Tensor K)
    (x : D.L → A.L ⊕ B.L) (y : D.M → A.M) (z : D.M → B.M) (w : D.R → A.R ⊕ B.R)
    (agree : ∀ i j k, entry A B (x i) (y j) (z j) (w k) = D.val i j k) :
    Deg (A.sum B) D := by
  refine ⟨⟨fun i => side pt pt (x i),fun j => Sum.elim (pt (y j)) (pt (z j)),
    fun k => side pt pt (w k)⟩,0,?_⟩
  intro i j k
  dsimp only
  erw [Tensor.sum_form]
  rw [← agree]
  cases x i <;> cases w k <;> dsimp only [side,Sum.elim_inl,Sum.elim_inr,entry]
  all_goals try rw [Tensor.at_pt]
  all_goals simp only [Tensor.form,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
  all_goals first | exact Lead.exact _ | exact Lead.zero

def row {a b p : ℕ} (e : Fin a ⊕ Fin b ≃ Fin (a+b))
    (i : Fin (a+b) × Fin p) : (Fin a × Fin p) ⊕ (Fin b × Fin p) :=
  match e.symm i.1 with
  | .inl x => .inl (x,i.2)
  | .inr x => .inr (x,i.2)

theorem join (K : Type u) [Field K] (a b p k : ℕ) :
    Deg ((multiplication K a p k).sum (multiplication K b p k))
      (multiplication K (a+b) p k) := by
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := Fintype.equivFinOfCardEq (by simp)
  refine shared _ _ _ (row e) id id (row e) ?_
  rintro ⟨i,h⟩ j ⟨o,t⟩
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨o,rfl⟩ := e.surjective o
  cases i <;> cases o <;> simp [row,entry,multiplication] <;> rfl

theorem collect_rows {ι : Type} (l : List ι) (A : ι → Tensor K) (h : ι → ℕ) (p k : ℕ)
    (step : ∀ i ∈ l, Deg (A i) (multiplication K (h i) p k)) :
    Deg (collect (l.map A)) (multiplication K (l.map h).sum p k) := by
  induction l with
  | nil =>
    refine ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩,0,?_⟩
    intro i
    exact i.1.elim0
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,collect]
    exact ((step i List.mem_cons_self).sum
      (ih (fun j hj => step j (List.mem_cons_of_mem i hj)))).trans (join ..)

theorem consume {T : Tensor K} {V : Box} {a b q p k J r : ℕ} (h : AtOne T)
    (formula : Ranked r (multiplication K a b q)) (room : r ≤ J)
    (side : p ≤ V 2*b) (width : k ≤ V 0*q) :
    Deg (source T V J) (multiplication K (V 1*a) p k) :=
  (take_matrix V J h).trans ((outer formula room).trans (crop K le_rfl side width))

end ThinMatmul.Border.Strip

