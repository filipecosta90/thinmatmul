import InputBits

/-! Pack the coefficient stream across arbitrary word boundaries, even
when a single coefficient traverses several words. Bits in the final
short word have the same offsets as in a full word. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace ThinMatmul.WordRAM.Input
open PackedRam (width width_bounds blocks blocks_bounds)
open Straight (Grid)
open Monic (V digits op)
variable {p r n m g W i j k : ℕ}


def pack (hp : 2≤p) (W : ℕ) (X : Square p r n) :=
  stream 1 W (length n r p) (fun k => (flag hp X k).toNat)

theorem pack_length (hp : 2≤p) (W : ℕ) (X : Square p r n) :
    (pack hp W X).length = blocks (length n r p) W := by
  rw [pack,stream,length_tabulate]

theorem pack_field (hp : 2≤p) (hr : 0<r) (hw : 0<W) (X : Square p r n) (i : ℕ) :
    lookup (pack hp W X) i < 2^W ∧
    ∀ j < W, (lookup (pack hp W X) i).testBit j = flag hp X (i*W+j) := by
  have q : Fields 1 W (pack hp W X) (fun k => (flag hp X k).toNat) := by
    apply fields_stream hw
    · intro k; cases flag hp X k <;> decide
    · intro k hk; rw [flag_past hp hr X _ hk];rfl
  refine ⟨by simpa only [mul_one] using (q i).1,?_⟩
  intro j hj
  have eq := (q i).2 j hj 0 (by decide)
  rw [mul_one,add_zero] at eq
  rw [eq]
  dsimp only
  cases flag hp X (i*W+j) <;> decide

theorem word_zero (hp : 2≤p) (hr : 0<r) (hw : 0<W) (i : ℕ) :
    lookup (pack hp W (0 : Square p r n)) i = 0 := by
  obtain ⟨size,e⟩ := pack_field hp hr hw (0 : Square p r n) i
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < W
  · rw [e _ h,flag_zero hp hr];simp
  rw [Nat.testBit_lt_two_pow (size.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))]
  simp

theorem flip_word (hp : 2≤p) (hr : 0<r) (hw : 0<W) (a : Position p r n) (i : ℕ) :
    lookup (pack hp W (flip a)) i =
      if i=a.offset/W then 2^(a.offset%W) else 0 := by
  obtain ⟨size,e⟩ := pack_field hp hr hw (flip a) i
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < W
  · rw [e _ hj]
    have eq : i*W+j = a.offset ↔ i = a.offset/W ∧ j = a.offset%W := by
      constructor
      · intro k
        rw [← k,(unpair hj).1,(unpair hj).2];exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩;exact PackedRam.index_split _ _
    split
    · rename_i hi
      apply Bool.eq_iff_iff.mpr
      rw [flag_flip hp hr,eq,Nat.testBit_two_pow,decide_eq_true_eq]
      exact ⟨fun e => e.2.symm,fun e => ⟨hi,e.symm⟩⟩
    · rename_i hi
      apply Bool.eq_iff_iff.mpr
      simp [flag_flip hp hr,eq,hi]
  rw [Nat.testBit_lt_two_pow (size.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hj)))]
  have ne : a.offset%W ≠ j := ((Nat.mod_lt _ hw).trans_le (le_of_not_gt hj)).ne
  split <;> simp [ne]

end ThinMatmul.WordRAM.Input
