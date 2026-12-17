import StartRows

/-! Concatenate the digit blocks by structural recursion. A scan over
an ordinal list inverts an injection, including the possibility of
no preimage. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open SpareCopies Layer IntegralLayers WindowPower GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H P : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

open PackedFourier.X (bundle)
universe u
variable {F : Type u} [Lean.Grind.CommRing F]

open PackedFourier.X (index join)
open Fourier (Digit factors encode modulus)
variable {A B : Type} {N : ℕ}

def locate [DecidableEq B] (a : A ≃ Fin N) (f : A → B) (y : B) :=
  ((List.finRange N).map a.symm).find? (fun i => decide (f i=y))

theorem locate_eq [DecidableEq B] (a : A ≃ Fin N) (f : A → B)
    (inj : Function.Injective f) (y : B) : locate a f y = lookup f y := by
  let ls := (List.finRange N).map a.symm
  have mem (i : A) : i ∈ ls := List.mem_map.mpr ⟨a i,List.mem_finRange _,a.symm_apply_apply _⟩
  unfold lookup locate
  split
  · rename_i h
    cases e : ls.find? (fun i => decide (f i = y)) with
    | none =>
      have no := List.find?_eq_none.mp e h.choose (mem h.choose)
      simp [h.choose_spec] at no
    | some j =>
      have ee := List.find?_some e
      have eq : f j = y := of_decide_eq_true ee
      exact congrArg some (inj (eq.trans h.choose_spec.symm))
  · rename_i h
    apply List.find?_eq_none.mpr
    intro i _
    simp [show f i ≠ y from fun eq => h ⟨_,eq⟩]

theorem join_inj (l r : List (SpareCopies.Factor F)) {x z : coords l} {y w : coords r}
    (e : join l r x y = join l r z w) : x = z ∧ y = w := by
  induction l with
  | nil => exact ⟨Subsingleton.elim (α:=Unit) x z,e⟩
  | cons a l ih =>
    change (x.1,join l r x.2 y) = (z.1,join l r z.2 w) at e
    obtain ⟨head,tail⟩ := Prod.mk.inj e
    exact ⟨Prod.ext head (ih tail).1,(ih tail).2⟩

variable (ds : List (Digit F))
def encodeIndex : (t : ℕ) → (Fin t → Fin (Fourier.modulus ds)) → coords (bundle ds t)
    | 0, _ => ()
    | i+1, j => merge (factors ds) (bundle ds i) (Fourier.encode ds (j 0))
        (encodeIndex i (j ∘ Fin.succ))

theorem encodeIndex_eq (t : ℕ) : encodeIndex ds t = index ds t := by
  induction t with
  | zero => rfl
  | succ t ih => funext j;rw [encodeIndex,index,merge_eq,ih]

theorem index_inj (ok : Fourier.compatible ds) (t : ℕ) :
    Function.Injective (index ds t) := by
  induction t with
  | zero => exact fun _ _ _ => funext (fun i => Fin.elim0 i)
  | succ i ih =>
    intro x y e
    rw [index,index] at e
    obtain ⟨head,tail⟩ := join_inj _ _ e
    funext z
    refine Fin.cases (Fourier.encode_inj ds ok head) (fun j => ?_) z
    exact congrFun (ih tail) j

def inverse (z : coords (bundle ds t)) :=
  letI := (Decisions.copies ds t).coordEq
  (locate finFunctionFinEquiv (encodeIndex ds t) z).getD
    (fun _ => ⟨0,Fourier.modulus_pos _⟩)

theorem inverse_eq (ok : Fourier.compatible ds) (z : coords (bundle ds t)) :
    inverse ds z = PackedFourier.X.name ds z := by
  let inst := (Decisions.copies ds t).coordEq
  unfold inverse
  rw [encodeIndex_eq,locate_eq _ _ (index_inj ds ok t)]
  simp only [lookup,PackedFourier.X.name]
  split <;> rfl

end ThinMatmul.IntegralAlgebra.Initial.Replay
