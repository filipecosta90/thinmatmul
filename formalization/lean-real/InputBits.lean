import InputColumn

/-! Random access to the contiguous row-order bit string, using the
coefficient order and zero padding of the RAM table implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace ThinMatmul.WordRAM.Input
open PackedRam (width width_bounds blocks blocks_bounds)
open Straight (Grid)
open Monic (V digits op)
variable {p r n m g W i j k : ℕ}


def length (n r p : ℕ) := n*n*(r*width p)

def Position.offset (a : Position p r n) :=
  (a.row.val*n+a.col.val)*(r*width p)+(a.coord.val*width p+a.bit.val)

theorem Position.inside (a : Position p r n) : a.offset < length n r p :=
  pair_lt (pair_lt a.row.isLt a.col.isLt) (pair_lt a.coord.isLt a.bit.isLt)

theorem locate (h : k < length n r p) : ∃ a : Position p r n, a.offset = k := by
  have e : k < n*n*(r*width p) := h
  obtain ⟨a,b⟩ := split_lane e
  obtain ⟨u,v⟩ := split_lane a
  obtain ⟨i,j⟩ := split_lane b
  refine ⟨⟨⟨_,u⟩,⟨_,v⟩,⟨_,i⟩,⟨_,j⟩⟩,?_⟩
  dsimp only [Position.offset]
  rw [PackedRam.index_split,PackedRam.index_split,PackedRam.index_split]

def flag (hp : 2≤p) (X : Square p r n) (k : ℕ) :=
  (lookup (compact (digits hp r) X) (k/(r*width p))).testBit (k%(r*width p))

theorem flag_at (hp : 2≤p) (X : Square p r n) (a : Position p r n) :
    flag hp X a.offset = ((X (a.row,a.col)) a.coord).val.testBit a.bit.val := by
  let : NeZero p := ⟨by omega⟩
  have small (k : Fin r) : (X (a.row,a.col) k).val < 2^width p :=
    (ZMod.val_lt _).trans_le (width_bounds hp).1
  obtain ⟨hi,hj⟩ := unpair (i:=a.row.val*n+a.col.val) (pair_lt a.coord.isLt a.bit.isLt)
  rw [flag,Position.offset,hi,hj,compact_at,Monic.digits_load]
  exact strands_bit _ small a.coord a.bit.isLt

theorem flag_past (hp : 2≤p) (hr : 0<r) (X : Square p r n) (k : ℕ)
    (h : length n r p ≤ k) : flag hp X k = false := by
  have hw : 0<width p := Nat.succ_pos _
  have big : (compact (digits hp r) X).length ≤ k/(r*width p) := by
    rw [compact,PackedRam.rowOrder_length]
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr hw)).mpr h
  rw [flag,past big]
  simp

theorem flag_zero (hp : 2≤p) (hr : 0<r) (k : ℕ) :
    flag hp (0 : Square p r n) k = false := by
  by_cases h : k < length n r p
  · obtain ⟨a,rfl⟩ := locate h
    simp [flag_at]
  exact flag_past hp hr _ _ (le_of_not_gt h)

theorem flag_flip (hp : 2≤p) (hr : 0<r) (a : Position p r n) (k : ℕ) :
    flag hp (flip a) k = true ↔ k = a.offset := by
  constructor
  · intro hk
    have h : k < length n r p := by
      by_contra! bad
      rw [flag_past hp hr _ _ bad] at hk
      contradiction
    obtain ⟨z,rfl⟩ := locate h
    rw [flag_at,valid_flip hp] at hk
    split at hk
    · rename_i same
      have bit := of_decide_eq_true (Nat.testBit_two_pow.symm.trans hk)
      have row := congrArg Prod.fst same.1
      have col := congrArg Prod.snd same.1
      dsimp only at row col
      rw [Position.offset,Position.offset,row,col,same.2,bit]
    · simp at hk
  · rintro rfl
    simp [flag_at,valid_flip hp]

end ThinMatmul.WordRAM.Input
