import InputProbe

/-! At an integral number of elements per word the contiguous packing
is precisely the input stream of the upper-bound construction. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace ThinMatmul.WordRAM.Input
open PackedRam (width width_bounds blocks blocks_bounds)
open Straight (Grid)
open Monic (V digits op)
variable {p r n m g W i j k : ℕ}


theorem blocks_scale {s : ℕ} (hg : 0<g) (hs : 0<s) (z : ℕ) :
    blocks (z*s) (g*s) = blocks z g := by
  have big := Nat.mul_pos hg hs
  apply Nat.le_antisymm
  · apply PackedRam.blocks_min big
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right s (blocks_bounds z hg).1
  · apply PackedRam.blocks_min hg
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.mul_assoc]
    exact (blocks_bounds _ big).1

theorem aligned (hp : 2≤p) (hr : 0<r) (hg : 0<g) (X : Square p r n) :
    pack hp (g*(r*width p)) X = binary (digits hp r) g X := by
  have s : 0 < r*width p := Nat.mul_pos hr (Nat.succ_pos _)
  have hw := Nat.mul_pos hg s
  have e := binary_fields (digits hp r) hg X
  rw [Monic.digits_bits] at e
  apply same_list
  · rw [pack_length,length,blocks_scale hg s,binary,stream,length_tabulate]
  intro i _
  have q := pack_field hp hr hw X i
  apply digit_ext s _ _ q.1 (e i).1
  intro k hk j hj
  rw [q.2 _ (pair_lt hk hj),(e i).2 _ hk _ hj]
  rw [←Nat.mul_assoc i g (r*width p),←Nat.add_assoc,←Nat.add_mul,flag,
      (unpair hj).1,(unpair hj).2]

theorem lanes_forced {T : Tree (Output p r n m)} {Q : List ℕ}
    (hp : 2≤p) (hr : 0<r) (hm : 0<m) (hg : 0<g)
    (good : ∀ X, (T.run (lookup (binary (digits hp r) g X))).1 = answer Q hr hm X) :
    ∀ i < blocks (n*n) g, i ∈ trace T := by
  have s : 0 < r*width p := Nat.mul_pos hr (Nat.succ_pos _)
  rw [←blocks_scale hg s]
  refine every_word (Nat.mul_pos hg s) (hp:=hp) (hr:=hr) (hm:=hm) (Q:=Q) ?_
  intro X
  rw [aligned hp hr hg,good]

end ThinMatmul.WordRAM.Input
