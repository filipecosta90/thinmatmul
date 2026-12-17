import RamIO

/-! Fetch the scalar matrix and the row-aligned groups from the same
unpadded input format. The last group's high lanes are synthesized by
the width mask and never read as entries of the next row. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}

open Straight
variable {I J O : Type} {a b c W : ℕ} {l : List (Digit A)} {p : Chip C}
open scoped Classical
noncomputable section

open PackedRam (rowOrder adjacent left matrix)


theorem same_list {T U : List ℕ} (size : T.length = U.length)
    (eq : ∀ i < T.length, lookup T i = lookup U i) : T = U := by
  apply List.ext_getElem size
  intro i hi hj
  have := eq i hi
  simpa only [lookup,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using this

theorem compact_at (l : List (Digit A)) (x : Grid a b → A) (i : Fin a) (j : Fin b) :
    lookup (compact l x) (i.val*b+j.val) = load 0 (x (i,j)) l := by
  have h : i.val*b+j.val < (compact l x).length := by
    rw [compact,PackedRam.rowOrder_length]
    exact pair_lt i.isLt j.isLt
  rw [lookup,List.getElem?_eq_getElem h]
  exact PackedRam.concatenate_entry (fun i j => load 0 (x (i,j)) l) i j _

def binary (l : List (Digit A)) (g : ℕ) (x : Grid a b → A) :=
  stream (lengthBits 0 l) g (a*b) (lookup (compact l x))

theorem binary_fields (l : List (Digit A)) (hg : 0 < g) (x : Grid a b → A) :
    Fields (lengthBits 0 l) g (binary l g x) (lookup (compact l x)) := by
  have tail : ∀ i, a*b ≤ i → lookup (compact l x) i = 0 :=
    fun i hi => past (by rw [compact,PackedRam.rowOrder_length];exact hi)
  refine fields_stream hg _ ?_ tail
  intro i
  by_cases hi : i < a*b
  · obtain ⟨u,v⟩ := split_lane hi
    have e := compact_at l x ⟨_,u⟩ ⟨_,v⟩
    dsimp only at e
    rw [PackedRam.index_split] at e
    rw [e]
    exact load_bound ..
  rw [tail i (not_lt.mp hi)]
  exact Nat.two_pow_pos _

def singles (s g n : ℕ) (T : List ℕ) := tabulate n fun i => extract s g T i 1

theorem singles_eq (hs : 0 < lengthBits 0 l) (hg : 0 < g) (x : Grid a b → A) :
    singles (lengthBits 0 l) g (a*b) (binary l g x) = compact l x := by
  have ok := binary_fields l hg x
  apply same_list (by simp [singles,compact,PackedRam.rowOrder_length])
  intro i hi
  rw [singles,length_tabulate] at hi
  rw [singles,read_cell hi]
  have e : lookup (compact l x) i < 2^(1*lengthBits 0 l) := by
    obtain ⟨u,v⟩ := split_lane hi
    have m := compact_at l x ⟨_,u⟩ ⟨_,v⟩
    dsimp only at m
    rw [PackedRam.index_split] at m
    rw [m,one_mul]
    exact load_bound ..
  apply digit_ext hs _ _ (extract_fit ..) e
  intro k hk j hj
  have z := extract_bit hg ok i hg hk hj
  simpa only [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk),Nat.add_zero,Nat.zero_mul,Nat.zero_add] using z

def segment (s g b : ℕ) (T : List ℕ) (i j : ℕ) :=
  extract s g T (i*b+j*g) (min g (b-j*g))

def align (s g a b : ℕ) (T : List ℕ) :=
  tabulate (a*blocks b g) fun i => segment s g b T (i/blocks b g) (i%blocks b g)

theorem segment_fit (s g b : ℕ) (T : List ℕ) (i j : ℕ) :
    segment s g b T i j < 2^(g*s) :=
  (extract_fit ..).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right s (min_le_left ..)))

theorem segment_bit {T : List ℕ} {f : ℕ → ℕ} (hg : 0 < g) (ok : Fields s g T f)
    (b i j : ℕ) {k w : ℕ} (hk : k < g) (hw : w < s) :
    (segment s g b T i j).testBit (k*s+w) =
    if j*g+k < b then (f (i*b+(j*g+k))).testBit w else false := by
  unfold segment
  split
  · rw [extract_bit hg ok _ (min_le_left ..) (by omega) hw,add_assoc]
  · exact Nat.testBit_lt_two_pow ((extract_fit ..).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right s
        (show min g (b-j*g) ≤ k by omega)).trans (Nat.le_add_right _ _))))

theorem align_eq (hs : 0 < lengthBits 0 l) (hg : 0 < g) (x : Grid a b → A) :
    align (lengthBits 0 l) g a b (binary l g x) = grouped l g x := by
  apply same_list (by simp [align,grouped,compact,PackedRam.rowOrder_length])
  intro t ht
  rw [align,length_tabulate] at ht
  rw [align,read_cell ht]
  obtain ⟨hi,hj⟩ := split_lane ht
  have e := compact_at (layout l g) (adjacent g x) ⟨_,hi⟩ ⟨_,hj⟩
  dsimp only at e
  rw [PackedRam.index_split] at e
  rw [grouped,e,load_layout]
  apply digit_ext hs _ _ (segment_fit ..) (strands_fit _ (fun _ => load_bound ..))
  intro k hk j hj'
  rw [segment_bit hg (binary_fields l hg x) _ _ _ hk hj',
    strands_bit _ (fun _ => load_bound ..) ⟨k,hk⟩ hj']
  simp only [adjacent]
  split
  · next hit =>
    rw [compact_at l x ⟨_,hi⟩ ⟨_,hit⟩]
  · simp

end
end ThinMatmul.WordRAM
