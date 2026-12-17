import ThinMatmul.BinarySlice

/-!
# Refining the ordinary block into three groups

Partition its p+2 dot coordinates into p, 1 and 1. The resulting
four labels have the same child maps, multiplicities and triangular
order as the older four-block proof. The parent bases can differ.
-/
namespace ThinMatmul.BinarySplit.Refinement
open Lean.Grind ThinMatmul.Panel ThinMatmul.PolynomialSplit
open ThinMatmul.Interpolate (Local sourceLength targetLength child four_cases)
open ThinMatmul.BatchRestriction (Cell cells coefficient)
universe u
variable {K : Type u} [Field K] {p a b c r t : Nat}

def collapse (l : Fin 4) : Fin 4 := if l = 3 then 3 else 0

def channel (l : Fin 4) (i : Fin p) : Fin (p+2) :=
  if l = 0 then i.castSucc.castSucc else if l = 1 then (Fin.last p).castSucc
    else Fin.last (p+1)

def embed (l : Fin 4) (x : Local p) : Local (p+2) := (channel l x.1,x.2)

theorem channel_eq (l j : Fin 4) (hl : l ≠ 3) (hj : j ≠ 3) (i k : Fin p) :
    channel l i = channel j k ↔ l = j ∧ (l = 0 → i = k) := by
  rcases four_cases l with rfl|rfl|rfl|rfl <;>
    rcases four_cases j with rfl|rfl|rfl|rfl <;>
    first | contradiction | (simp [channel,Fin.ext_iff] <;> omega)

theorem from_length (a b c : Nat) (l : Fin 4) :
    sourceLength a b c (collapse l) = sourceLength a b c l := by
  by_cases h : l = 3 <;> simp [sourceLength,collapse,h]

theorem to_length (a b c : Nat) (l : Fin 4) :
    targetLength a b c (collapse l) = targetLength a b c l := by
  by_cases h : l = 3 <;> simp [targetLength,collapse,h]

def entry (a b c r t : Nat) (x y : Local p) (l j : Fin 4) : K :=
  slice a b c r t (embed l x) (embed j y) (collapse l) (collapse j)

theorem lower (size : (p+1)*r = b+c+a) (ht : t ≤ a)
    (x y : Local p) (l j : Fin 4) (hx : x.2 < sourceLength a b c l) (lt : l < j) :
    entry a b c r t x y l j = (0:K) := by
  have hl : l ≠ 3 := by omega
  by_cases hj : j = 3
  · exact slice_zero size ht (embed l x) (embed j y) _ _
      (by rw [from_length]; exact hx)
      (.inl (ite_eq_right hl)) (.inr (ite_eq_left hj)) (by simp [collapse,hl,hj])
  have ne : (embed j y).1 ≠ (embed l x).1 := fun e =>
    (show j ≠ l by omega) ((channel_eq j l hj hl y.1 x.1).mp e).1
  have h := fits_single (K := K) (embed l x) (b := b)
    (by simpa [sourceLength,hl,embed] using hx)
  simp only [entry,collapse,hl,hj,ite_false,slice,source,readout,ite_true,
    U_shift,pull_U (r := r) (by omega) (h.shifted ht),shiftRows,single,ne,shift_zero,zero_at]

theorem diagonal (size : (p+1)*r = b+c+a) (ht : t ≤ a)
    (x y : Local p) (l : Fin 4) (hx : x.2 < sourceLength a b c l)
    (hy : y.2 < targetLength a b c l) :
    entry a b c r t x y l l = (child t x y l : K) := by
  unfold entry
  rw [slice_diagonal size ht _ _ _
    (by rw [from_length]; exact hx) (by rw [to_length]; exact hy)
    (by unfold collapse; split <;> simp)]
  by_cases h : l = 3
  · simp [child,h,collapse,embed]
  · simp [child,collapse,h,embed,channel_eq l l h h]

theorem factor (size : (p+1)*r = b+c+a) (t : Fin (a+1)) (x y : Local p)
    (l j : Fin 4) (hx : x.2 < sourceLength a b c l) :
    total (cells p (b+r)).entries (fun i =>
      total (cells p (b+r+a)).entries (fun o =>
        coefficient t i o * (inputMap a b c r (collapse l) (embed l x) i *
          outputMap a b c r (collapse j) (embed j y) o))) =
      entry (K := K) a b c r t.val x y l j :=
  factor_slice size t (embed l x) (embed j y) (collapse l) (collapse j)
    (by rw [from_length]; exact hx)

end ThinMatmul.BinarySplit.Refinement

namespace ThinMatmul.BinarySplit.Refinement
open Lean.Grind Panel PolynomialSplit
open Interpolate (Local sourceLength targetLength child)
open BatchRestriction (Cell cells cells_nd coefficient impulse scaleRows sumRows shifted_sum shifted)
universe u
variable {K : Type u} [Field K] {p a b c r t : Nat}

/-- Ordinary channels use the inverse on the complement of the quotient. -/
def readout (r b c : Nat) (l : Fin 4) (y : Local p) (g : Rows K (p+1)) :=
  if l = 3 then Q r b c g y.2 else corrected r b c g (channel l y.1) y.2

theorem readout_add (r b c : Nat) (j : Fin 4) (y : Local p)
    (g h : Rows K (p+1)) :
    readout r b c j y (g+h) = readout r b c j y g + readout r b c j y h := by
  unfold readout
  rw [corrected_add,Q_add]
  split <;> rfl

theorem readout_scale (r b c : Nat) (j : Fin 4) (y : Local p)
    (d : K) (g : Rows K (p+1)) :
    readout r b c j y (scaleRows d g) = d * readout r b c j y g := by
  unfold readout
  rw [corrected_scale,Q_scale]
  split <;> rfl

theorem readout_sum {I : Type} (r b c : Nat) (j : Fin 4) (y : Local p)
    (l : List I) (f : I → Rows K (p+1)) :
    readout r b c j y (sumRows l f) = total l (fun i => readout r b c j y (f i)) := by
  induction l with
  | nil =>
    have h := readout_add r b c j y (0 : Rows K (p+1)) 0
    rw [AddCommMonoid.add_zero] at h
    change readout r b c j y (0 : Rows K (p+1)) = 0
    grind
  | cons i l ih =>
    have e : sumRows (i::l) f = f i + sumRows l f := rfl
    rw [e,readout_add,ih,total_cons]

def matrix (a b c r t : Nat) (x y : Local p) (l j : Fin 4) : K :=
  readout r (b+a) c j y (shiftRows t (source a b c r (collapse l) (embed l x)))

/-- On and above the diagonal the correction vanishes. No condition
on off-diagonal entries below the diagonal is needed. -/
theorem agrees (size : (p+1)*r = b+c+a) (ht : t ≤ a)
    (x y : Local p) (l j : Fin 4) (hx : x.2 < sourceLength a b c l) (le : l ≤ j) :
    matrix a b c r t x y l j = (entry a b c r t x y l j : K) := by
  by_cases e : j = 3
  · simp [matrix,readout,entry,slice,BinarySplit.readout,e,collapse,embed]
  have ne : l ≠ 3 := by omega
  have z : lift r p (b+a) c (0:Poly K) = 0 := by
    have eq := lift_add r p (b+a) c (0:Poly K) 0
    rw [AddCommMonoid.add_zero] at eq
    exact ((AddCommGroup.add_right_inj _ _ _).mp ((AddCommMonoid.add_zero _).trans eq)).symm
  have h := fits_single (K := K) (embed l x) (b := b)
    (by simpa [sourceLength,ne,embed] using hx)
  simp only [matrix,readout,e,ite_false,entry,slice,BinarySplit.readout,
    collapse,ne,source,ite_true,corrected,U_shift,
    Q_U (c := c) (r := r) (by omega) (h.shifted ht),z,AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,AddCommMonoid.add_zero]
  rfl

theorem triangular (size : (p+1)*r = b+c+a) (ht : t ≤ a)
    (x y : Local p) (l j : Fin 4) (hx : x.2 < sourceLength a b c l) (lt : l < j) :
    matrix a b c r t x y l j = (0:K) :=
  (agrees size ht _ _ _ _ hx (Fin.le_of_lt lt)).trans (lower size ht x y l j hx lt)

theorem same (size : (p+1)*r = b+c+a) (ht : t ≤ a)
    (x y : Local p) (l : Fin 4) (hx : x.2 < sourceLength a b c l)
    (hy : y.2 < targetLength a b c l) :
    matrix a b c r t x y l l = (child t x y l : K) :=
  (agrees size ht _ _ _ _ hx (Fin.le_refl _)).trans (diagonal size ht x y l hx hy)

end ThinMatmul.BinarySplit.Refinement
