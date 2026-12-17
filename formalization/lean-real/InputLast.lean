import InputCoded
import RamLastFactory

/-! Apply the decision-tree bound to the actual packed-output contract.
The polynomial table, dimensions and second argument may all be fixed
before the first probe of X. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace ThinMatmul.WordRAM.Input
open PackedRam (width width_bounds blocks blocks_bounds)
open Straight (Grid)
open _root_.ThinMatmul.WordRAM.Monic (V digits op)
variable {p r n m g W i j k : ℕ}

variable {Q : List ℕ} {T : Procedure} {hp : 2≤p}
  {h C D t Z w M : ℕ} {src : Designer}
open PackedRam (lanes lanes_pos)
open Real

/-- A probe computation producing the byte-for-byte answer of Last.polynomial,
with either lane-aligned storage or a contiguous stream of W-bit input words. -/
def Executes (hp : 2≤p) (r n m W : ℕ) (src : Designer) (M h C D t : ℕ)
    (Q : List ℕ) (T : Procedure) : Prop :=
  let g := lanes h (r*width p)
  ∀ (X : Square p r n) (Y : Output p r n m),
    ((T (binary (digits hp r) g Y)).run (lookup (pack hp W X))).1 =
      Last.polynomial src p r M h C D t n m Q
        (binary (digits hp r) g X) (binary (digits hp r) g Y)

theorem as_packed (made : Last.Made src (Monic.digits_valid hp r) M h C D t n m Z k)
    (code : Executes hp r n m W src M h C D t Q T) :
    PackedCorrect hp r n m W (lanes h (r*width p)) Q T := by
  intro X Y
  have z := made.2 (Monic.arithmetic hp r Q) X Y
  rw [Monic.digits_bits] at z
  rw [code X Y,Last.polynomial,dite_eq_left hp]
  exact z

theorem last_words (made : Last.Made src (Monic.digits_valid hp r) M h C D t n m Z k)
    (hr : 0<r) (hm : 0<m) (hw : 0<W)
    (code : Executes hp r n m W src M h C D t Q T) :
    let g := lanes h (r*width p)
    (∀ i < blocks (length n r p) W, i ∈ path hp hr hm n g T) ∧
    blocks (length n r p) W ≤ (path hp hr hm n g T).length :=
  encoded_words hr hm hw (lanes_pos _ _) (as_packed made code)

theorem last_aligned (made : Last.Made src (Monic.digits_valid hp r) M h C D t n m Z k)
    (hr : 0<r) (hm : 0<m)
    (code : let g := lanes h (r*width p)
            ∀ (X : Square p r n) (Y : Output p r n m),
       ((T (binary (digits hp r) g Y)).run (lookup (binary (digits hp r) g X))).1 =
        Last.polynomial src p r M h C D t n m Q
          (binary (digits hp r) g X) (binary (digits hp r) g Y)) :
    let g := lanes h (r*width p)
    (∀ i < blocks (n*n) g, i ∈ path hp hr hm n g T) ∧
    blocks (n*n) g ≤ (path hp hr hm n g T).length := by
  intro g
  have wide : 0 < r*width p := Nat.mul_pos hr (Nat.succ_pos _)
  have hg : 0<g := lanes_pos _ _
  have z : Executes hp r n m (g*(r*width p)) src M h C D t Q T := by
    intro X Y
    rw [aligned hp hr hg]
    exact code X Y
  rw [←blocks_scale hg wide]
  exact last_words made hr hm (Nat.mul_pos hg wide) z

noncomputable section
def scale (w : ℕ) := (w:ℝ)+windowRatio 1

theorem scale_pos (w : ℕ) : 0<scale w :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (ratio_pos zero_lt_one)

theorem measure (hn : 2≤n) (hp : 2≤p) (hr : 0<r)
    (space : Space n (windowRatio 1) C h n n k w) :
    0<w*h ∧ target n r p/scale w ≤ (blocks (length n r p) (w*h):ℝ) ∧
      (blocks (length n r p) (w*h):ℝ) ≤ (2*scale w+1)*target n r p := by
  have h₀ := logb_pos (by norm_num : (1:ℝ)<2) (show 1<(n:ℝ) by exact_mod_cast (show 1<n by omega))
  have hr₀ := ratio_pos (b:=(1:ℝ)) zero_lt_one
  have hw : 0<w*h := by
    by_contra! no
    have e := space.lower
    rw [Nat.eq_zero_of_le_zero no,Nat.cast_zero,mul_zero] at e
    exact h₀.not_ge e
  refine ⟨hw,cost hn hp hr hw (scale_pos w) (space.upper.trans ?_) (space.lower.trans ?_)⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr₀.le) h₀.le
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem last_lower (hn : 2≤n) (hr : 0<r) (hm : 0<m)
    (space : Space n (windowRatio 1) C h n n k w)
    (made : Last.Made src (Monic.digits_valid hp r) (2^(w*h)) h C D t n m Z k)
    (code : Executes hp r n m (w*h) src (2^(w*h)) h C D t Q T) :
    target n r p / scale w ≤ ((path hp hr hm n (lanes h (r*width p)) T).length : ℝ) := by
  have cap := measure hn hp hr space
  exact cap.2.1.trans (Nat.cast_le.mpr (last_words made hr hm cap.1 code).2)

end

end ThinMatmul.WordRAM.Input
