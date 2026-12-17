import RamRead

/-! Removing padding requires at most two intervals per memory cell
because a matrix row has at least g columns. No large-integer
concatenations occur in the implementation. -/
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


def stride (b g : ℕ) := blocks b g * g

def padRows (b g : ℕ) (f : ℕ → ℕ) (u : ℕ) :=
  if u%stride b g < b then f (u/stride b g*b + u%stride b g) else 0

theorem pad_at (f : ℕ → ℕ) (i : ℕ) {j : ℕ} (hj : j < stride b g) :
    padRows b g f (i*stride b g+j) = if j < b then f (i*b+j) else 0 := by
  rw [padRows,(unpair hj).1,(unpair hj).2]

theorem align_fields {T : List ℕ} {f : ℕ → ℕ} (hg : 0 < g) (hb : 0 < b)
    (ok : Fields s g T f) (tail : ∀ i, a*b ≤ i → f i = 0) :
    Fields s g (align s g a b T) (padRows b g f) := by
  have pos : 0 < blocks b g := Nat.pos_of_mul_pos_right (hb.trans_le (blocks_bounds b hg).1)
  intro u
  let i := u/blocks b g
  let j := u%blocks b g
  have e : i*blocks b g+j = u := PackedRam.index_split ..
  have hj : j < blocks b g := Nat.mod_lt _ pos
  have pad {k : ℕ} (hk : k < g) :
      padRows b g f (u*g+k) = if j*g+k < b then f (i*b+(j*g+k)) else 0 := by
    have z : u*g+k = i*stride b g+(j*g+k) := by
      calc
        _ = (i*blocks b g+j)*g+k := by rw [e]
        _ = _ := by unfold stride;ring
    rw [z,pad_at f _ (pair_lt hj hk)]
  by_cases inside : u < a * blocks b g
  · rw [align,read_cell inside]
    refine ⟨segment_fit ..,?_⟩
    intro k hk w hw
    rw [pad hk,segment_bit hg ok _ _ _ hk hw]
    change (if j*g+k < b then (f (i*b+(j*g+k))).testBit w else false) = _
    split <;> simp
  rw [past (by simp [align];omega)]
  have large : a ≤ i := (Nat.le_div_iff_mul_le pos).mpr (not_lt.mp inside)
  refine ⟨Nat.two_pow_pos _,?_⟩
  intro k hk w hw
  rw [pad hk,tail _ ((Nat.mul_le_mul_right b large).trans (Nat.le_add_right ..))]
  simp

def stitch (s g b : ℕ) (T : List ℕ) (u : ℕ) :=
  let i := u/b
  let j := u%b
  let lo := min g (b-j)
  2^(lo*s) * extract s g T ((i+1)*stride b g) (g-lo) +
    extract s g T (i*stride b g+j) lo

theorem stitch_fit (s g b : ℕ) (T : List ℕ) (u : ℕ) :
    stitch s g b T u < 2^(g*s) := by
  let lo := min g (b-u%b)
  have eq : 2^(lo*s)*2^((g-lo)*s) = (2:ℕ)^(g*s) := by
    rw [← pow_add,← add_mul,Nat.add_sub_of_le (min_le_left ..)]
  unfold stitch
  dsimp only
  exact (Nat.add_lt_add_left (extract_fit ..) _).trans_le
    (by rw [← Nat.mul_succ,← eq]; exact Nat.mul_le_mul_left _ (extract_fit ..))

set_option maxHeartbeats 600000 in
theorem stitch_bit {f : ℕ → ℕ} {T : List ℕ} (hg : 0 < g) (hb : g ≤ b)
    (ok : Fields s g T (padRows b g f)) (u : ℕ) {k w : ℕ} (hk : k < g) (hw : w < s) :
    (stitch s g b T u).testBit (k*s+w) = (f (u+k)).testBit w := by
  let i := u/b
  let j := u%b
  let lo := min g (b-j)
  have le : lo ≤ g := min_le_left ..
  have jlt : j < b := Nat.mod_lt _ (hg.trans_le hb)
  have e : i*b+j = u := PackedRam.index_split ..
  have q : b ≤ stride b g := (blocks_bounds b hg).1
  change (2^(lo*s)*extract s g T ((i+1)*stride b g) (g-lo) +
    extract s g T (i*stride b g+j) lo).testBit _ = _
  rw [Nat.testBit_two_pow_mul_add _ (extract_fit ..)]
  by_cases front : k < lo
  · have t := Nat.mul_le_mul_right s front
    rw [Nat.succ_mul] at t
    have l : j+k < b := by unfold lo at front;omega
    rw [ite_eq_left (by omega),extract_bit hg ok _ le front hw,add_assoc,
      pad_at f _ (l.trans_le q),ite_eq_left l,← add_assoc,e]
  · have t := Nat.mul_le_mul_right s (not_lt.mp front)
    have l : k-lo < b := by omega
    have d : (k-lo)*s = k*s-lo*s := Nat.sub_mul ..
    rw [ite_eq_right (by omega),show k*s+w-lo*s = (k-lo)*s+w by omega,
      extract_bit hg ok _ (Nat.sub_le g lo) (by omega) hw]
    rw [show (i+1)*stride b g = (i+1)*stride b g + 0 by omega,add_assoc,zero_add,
      pad_at f _ (l.trans_le q),ite_eq_left l,Nat.succ_mul]
    rw [show i*b+b+(k-lo) = u+k by unfold lo at *;omega]

def unalign (s g a b : ℕ) (T : List ℕ) :=
  tabulate (blocks (a*b) g) (fun i => stitch s g b T (i*g))

theorem unalign_eq (hs : 0 < lengthBits 0 l) (hg : 0 < g) (hb : g ≤ b) (x : Grid a b → A) :
    unalign (lengthBits 0 l) g a b (grouped l g x) = binary l g x := by
  have ok := binary_fields l hg x
  have back := align_fields hg (hg.trans_le hb) ok (a:=a)
    (fun i hi => past (by rw [compact,PackedRam.rowOrder_length];exact hi))
  apply same_list (by simp [unalign,binary,stream])
  intro i hi
  rw [unalign,length_tabulate] at hi
  rw [← align_eq hs hg,unalign,read_cell hi]
  apply digit_ext hs _ _ (stitch_fit ..) (ok i).1
  intro k hk j hj
  rw [stitch_bit hg hb back _ hk hj,(ok i).2 _ hk _ hj]

end
end ThinMatmul.WordRAM
