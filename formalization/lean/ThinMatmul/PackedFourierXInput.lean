import ThinMatmul.PackedFourierXScale

/-! The input to each sparse computation is a coordinate read, or zero.
In particular the sparse realization hides no dense input conversion. -/
namespace ThinMatmul.PackedFourier.X
open Lean.Grind SpareCopies
open Fourier (Digit modulus root)
open MultiTensor (delta)
universe u
variable {K : Type u} [CommRing K] {C t h D : Nat}

theorem join_onto (l r : List (Factor K)) (z : coords (l++r)) :
    ∃ x y, join l r x y = z := by
  induction l with
  | nil => exact ⟨(),z,rfl⟩
  | cons a l ih =>
    obtain ⟨x,y,e⟩ := ih z.2
    exact ⟨(z.1,x),y,Prod.ext rfl e⟩

variable (ds : List (Digit K)) (ok : Fourier.compatible ds)

include ok in
theorem index_onto (z : coords (bundle ds t)) : ∃ j, index ds t j = z := by
  induction t with
  | zero => exact ⟨Fin.elim0,rfl⟩
  | succ t ih =>
    obtain ⟨x,y,rfl⟩ := join_onto (Fourier.factors ds) (bundle ds t) z
    obtain ⟨i,rfl⟩ := Fourier.encode_onto ds ok x
    obtain ⟨j,rfl⟩ := ih y
    exact ⟨Fin.cases i j,rfl⟩

open Classical in
noncomputable def name (z : coords (bundle ds t)) : Fin t → Fin (modulus ds) :=
  if h : ∃ j, index ds t j = z then h.choose else fun _ => ⟨0,Fourier.modulus_pos _⟩

include ok in
theorem name_read (z : coords (bundle ds t)) : index ds t (name ds z) = z := by
  have h := index_onto ds ok z
  rw [name,dite_eq_left h]
  exact h.choose_spec

include ok in
theorem column_at (x : Nat) (j : Fin (modulus ds)) :
    column ds x (Fourier.encode ds j) = delta x (Fourier.J j).val := by
  classical
  unfold column delta
  split
  · rename_i hx
    have e : Fourier.encode ds (Fourier.J ⟨x,hx⟩) = Fourier.encode ds j ↔
        x = (Fourier.J j).val := by
      rw [(Fourier.encode_inj _ ok).eq_iff]
      constructor
      · intro he
        rw [← he,Fourier.J_J]
      · intro he
        rw [show (⟨x,hx⟩ : Fin (modulus ds)) = Fourier.J j from Fin.ext he,Fourier.J_J]
    simp only [e]
  · rename_i hx
    rw [ite_eq_right (show x ≠ (Fourier.J j).val by omega)]

include ok in
theorem inputs_at (x : Fin t → Nat) (j : Fin t → Fin (modulus ds)) :
    inputs ds t x (index ds t j) = if ∀ i, x i = (Fourier.J (j i)).val then 1 else 0 := by
  induction t with
  | zero => rw [ite_eq_left (fun i => Fin.elim0 i)];rfl
  | succ t ih =>
    rw [inputs,index,combine_at,column_at ds ok,ih]
    simp only [Function.comp_apply,delta,Fin.forall_fin_succ]
    split <;> simp_all only [true_and,false_and,ite_false,Semiring.one_mul,Semiring.zero_mul]

noncomputable def key
    (p : Fin (h^(D-digits (bundle ds t)))) (z : cells h (bundle ds t)) :
    Fin (h^(D-digits (bundle ds t))) × addresses h (digits (bundle ds t)) × (Fin t → Nat) :=
  let a := SpareCopies.unpack h _ z
  (p,a.1,fun i => (Fourier.J (name ds a.2 i)).val)

open Classical in
include ok in
theorem load_key (hp : 0<h) (fit : digits (bundle ds t) ≤ D) (i : Fin (h^D))
    (x : Fin t → Nat) (p : Fin (h^(D-digits (bundle ds t)))) (z : cells h (bundle ds t)) :
    load ds hp fit i x p z =
      delta ((stripe hp fit i).1,(stripe hp fit i).2,x) (key (D:=D) ds p z) := by
  have e := inputs_at ds ok x (name ds (SpareCopies.unpack h _ z).2)
  rw [name_read ds ok] at e
  simp only [load,key,delta,e,Prod.ext_iff,funext_iff]
  grind

end ThinMatmul.PackedFourier.X
