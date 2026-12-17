import InputRate

/-! The result remains a lower bound when both the second matrix
and the answer use exactly the binary layout of the upper bound.
The second matrix and the specified polynomial are given for free
before the first query to the large matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace ThinMatmul.WordRAM.Input
open PackedRam (width width_bounds blocks blocks_bounds)
open Straight (Grid)
open Monic (V digits op)
variable {p r n m g W i j k : ℕ}


theorem load_injective (hp : 2≤p) {x y : V p r}
    (eq : load 0 x (digits hp r) = load 0 y (digits hp r)) : x = y := by
  let : NeZero p := ⟨by omega⟩
  have size (x : V p r) (i : Fin r) : (x i).val < 2^width p :=
    (ZMod.val_lt _).trans_le (width_bounds hp).1
  rw [Monic.digits_load,Monic.digits_load] at eq
  funext i
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < width p
  · have left := strands_bit (fun i => (x i).val) (size x) i h
    have right := strands_bit (fun i => (y i).val) (size y) i h
    rw [eq] at left
    exact left.symm.trans right
  have e := Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt h)
  rw [Nat.testBit_lt_two_pow ((size x i).trans_le e),Nat.testBit_lt_two_pow ((size y i).trans_le e)]

theorem binary_injective (hp : 2≤p) (hr : 0<r) (hg : 0<g) :
    Function.Injective (binary (digits hp r) g : Output p r n m → List ℕ) := by
  have hs : 0 < lengthBits 0 (digits hp r) := by
    rw [Monic.digits_bits];exact Nat.mul_pos hr (Nat.succ_pos _)
  intro X Y eq
  have same : compact (digits hp r) X = compact (digits hp r) Y := by
    rw [←singles_eq hs hg,←singles_eq hs hg,eq]
  funext u
  obtain ⟨i,j⟩ := u
  apply load_injective hp
  rw [←compact_at (digits hp r) X,←compact_at (digits hp r) Y,same]

abbrev Procedure := List ℕ → Tree (List ℕ)

def PackedCorrect (hp : 2≤p) (r n m W g : ℕ) (Q : List ℕ) (T : Procedure) :=
  ∀ (X : Square p r n) (Y : Output p r n m),
    ((T (binary (digits hp r) g Y)).run (lookup (pack hp W X))).1 =
      binary (digits hp r) g (PackedRam.matrix (bi (op p r Q)) X Y)

def path (hp : 2≤p) (hr : 0<r) (hm : 0<m) (n g : ℕ) (T : Procedure) :=
  ((T (binary (digits hp r) g (columns p n hr hm))).run (fun _ => 0)).2

variable {Q : List ℕ} {T : Procedure} {hp : 2≤p}

theorem encoded_bit (hr : 0<r) (hm : 0<m) (hw : 0<W) (hg : 0<g)
    (good : PackedCorrect hp r n m W g Q T) (a : Position p r n) :
    a.offset / W ∈ path hp hr hm n g T := by
  have z : (fun _ => 0) = lookup (pack hp W (0 : Square p r n)) := by
    funext j;exact (word_zero hp hr hw _).symm
  apply Tree.sensitive (y:=lookup (pack hp W (flip a)))
  · intro j ne;rw [flip_word hp hr hw,ite_eq_right ne]
  · rw [z,good,good]
    intro e
    have diff := changes hp Q hr hm a
    exact diff (congrFun (congrFun ((binary_injective hp hr hg e).symm) _) _)

theorem encoded_words (hr : 0<r) (hm : 0<m) (hw : 0<W) (hg : 0<g)
    (good : PackedCorrect hp r n m W g Q T) :
    (∀ i < blocks (length n r p) W, i ∈ path hp hr hm n g T) ∧
    blocks (length n r p) W ≤ (path hp hr hm n g T).length := by
  have all : ∀ i < blocks (length n r p) W, i ∈ path hp hr hm n g T := by
    intro i hi
    have h : i*W < length n r p := by
      have u := Nat.mul_le_mul_right W hi
      change (i+1)*W ≤ _ at u
      rw [Nat.succ_mul] at u
      have q := (blocks_bounds (length n r p) hw).2
      omega
    obtain ⟨a,ha⟩ := locate h
    have z := encoded_bit hr hm hw hg good a
    rwa [ha,Nat.mul_div_cancel _ hw] at z
  have inc : List.range (blocks (length n r p) W) ⊆ path hp hr hm n g T :=
    fun _ i => all _ (List.mem_range.mp i)
  exact ⟨all,by simpa only [List.length_range] using List.nodup_range.length_le_of_subset inc⟩

end ThinMatmul.WordRAM.Input
