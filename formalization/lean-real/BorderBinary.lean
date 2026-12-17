import BorderSquare
import ThinMatmul.BinarySlice

/-! The exact matrices from the two-block split, extended to the
polynomial ring. A mixed block vanishes against every held vector. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ThinMatmul.Border
open Polynomial BatchRestriction BinarySplit
universe u
variable {K : Type u} [Field K] {p a b c r : ℕ}

@[reducible] def root (K : Type u) [Field K] (p a b : ℕ) : Tensor K where
  L := Fin (a+1)
  M := Fin p × Fin b
  R := Fin p × Fin (b+a)
  val x y z := if y.1 = z.1 ∧ y.2.val + x.val = z.2.val then 1 else 0

theorem all_cells (p n : ℕ) (f : Cell p n → K[X]) :
    Panel.total (cells p n).entries f = ∑ i, f i := by
  have all : (cells p n).entries.toFinset = Finset.univ := by
    exact Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr ((cells p n).covers i)
  unfold Panel.total
  rw [← List.sum_toFinset _ (cells_nd p n),all]

theorem evaluate (size : (p+1)*r = b+c+a) (f : Fin (a+1) → K[X])
    (x y : Interpolate.Local (p+2)) (l j : Fin 4) (hx : x.2 < Interpolate.sourceLength a b c l) :
    (root K (p+1) a (b+r)).form f
      (BinarySplit.inputMap a b c r l x) (BinarySplit.outputMap a b c r j y) =
      ∑ t : Fin (a+1), f t * BinarySplit.slice a b c r t.val x y l j := by
  unfold Tensor.form root
  dsimp only
  apply Finset.sum_congr rfl
  intro t _
  rw [← factor_slice size t x y l j hx]
  simp_rw [all_cells,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  unfold coefficient shifted
  simp only [Prod.ext_iff, Fin.ext_iff]
  split <;> simp [mul_assoc]

theorem corner (size : (p+1)*r = b+c+a) (t : Fin (a+1))
    (x y : Interpolate.Local (p+2)) (l : Fin 4) (hx : x.2 < Interpolate.sourceLength a b c l)
    (hy : y.2 < Interpolate.targetLength a b c l) (label : l = 0 ∨ l = 3) :
    (root K (p+1) a (b+r)).form (pt t)
      (BinarySplit.inputMap a b c r l x) (BinarySplit.outputMap a b c r l y) =
      Interpolate.child t.val x y l := by
  rw [evaluate size _ _ _ _ _ hx]
  simp [pt,ite_mul,slice_diagonal size (Nat.le_of_lt_succ t.isLt) x y l hx hy label]

def binary (K : Type u) [Field K] (size : (p+1)*r = b+c+a) :
    Tri (root K (p+1) a (b+r)) (root K (p+2) a b) (root K 1 a c).mirror where
  low := ⟨pt,fun i => BinarySplit.inputMap a b c r 0 (i.1,i.2.val),
    fun i => BinarySplit.outputMap a b c r 0 (i.1,i.2.val)⟩
  high := ⟨pt,fun i => BinarySplit.inputMap a b c r 3 (0,i.2.val),
    fun i => BinarySplit.outputMap a b c r 3 (0,i.2.val)⟩
  left := by
    intro x y z
    dsimp only
    rw [corner size x _ _ 0 (by simp [Interpolate.sourceLength])
      (by simp [Interpolate.targetLength]) (Or.inl rfl)]
    simp [Interpolate.child,apply_ite,eq_comm]
  right := by
    rintro x ⟨i,y⟩ ⟨j,z⟩
    dsimp only
    erw [corner size x _ _ 3 (by simp [Interpolate.sourceLength])
      (by simp [Interpolate.targetLength]) (Or.inr rfl)]
    have e : i = j := Subsingleton.elim _ _
    simp [Interpolate.child,apply_ite,Tensor.mirror,e,add_comm,eq_comm]
  zero := by
    intro f y z
    dsimp only
    have fit : (y.1,y.2.val).2 < Interpolate.sourceLength a b c 0 := by
      simp [Interpolate.sourceLength]
    rw [evaluate size _ _ _ _ _ fit]
    apply Finset.sum_eq_zero
    intro t _
    rw [slice_zero size (Nat.le_of_lt_succ t.isLt) _ _ 0 3 fit
      (Or.inl rfl) (Or.inr rfl) (by decide),mul_zero]
end ThinMatmul.Border
