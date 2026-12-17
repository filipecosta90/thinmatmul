import InputAligned

/-! The exact number of input words has the stated order for any
word length comparable with the binary logarithm of the dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace ThinMatmul.WordRAM.Input
open PackedRam (width width_bounds blocks blocks_bounds)
open Straight (Grid)
open Monic (V digits op)
variable {p r n m g W i j k : ℕ}

noncomputable section
open Real
variable {C : ℝ}

def target (n r p : ℕ) : ℝ :=
  (n:ℝ)^2 * logb 2 ((p^r:ℕ):ℝ) / logb 2 n

theorem cost (hn : 2≤n) (hp : 2≤p) (hr : 0<r) (hw : 0<W) (hc : 0<C)
    (short : (W:ℝ) ≤ C*logb 2 n) (long : logb 2 n ≤ C*W) :
    target n r p/C ≤ (blocks (length n r p) W : ℝ) ∧
    (blocks (length n r p) W : ℝ) ≤ (2*C+1)*target n r p := by
  let A := blocks (length n r p) W
  let L := (n:ℝ)^2 * logb 2 ((p^r:ℕ):ℝ)
  have logpos : 0 < logb 2 (n:ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1<n by omega))
  have x : logb 2 (n:ℝ) ≤ n := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have p₀ : 2 ≤ p^r := hp.trans (le_self_pow₀ (by omega) hr.ne')
  have y : 1 ≤ logb 2 ((p^r:ℕ):ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
    exact_mod_cast p₀
  have z : logb 2 n ≤ L :=
    x.trans ((le_self_pow₀ (by exact_mod_cast (show 1≤n by omega)) (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) y))
  have s := field_log hp r
  have l₁ : L ≤ (length n r p:ℝ) := by
    unfold L length
    rw [pow_two,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left s.1 (by positivity)
  have l₂ : (length n r p:ℝ) ≤ 2*L := by
    unfold L length
    rw [pow_two,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left s.2 (by positivity)
  have count := blocks_bounds (length n r p) hw
  have lo : (length n r p:ℝ) ≤ A*(W:ℝ) := by exact_mod_cast count.1
  have hi : (A:ℝ)*W ≤ (length n r p:ℝ)+W := by exact_mod_cast count.2.le
  constructor
  · rw [target,div_le_iff₀ hc,div_le_iff₀ logpos]
    exact l₁.trans (lo.trans ((mul_le_mul_of_nonneg_left short (by positivity : 0≤(A:ℝ))).trans_eq
      (mul_assoc (A:ℝ) C _).symm))
  rw [target,←mul_div_assoc,le_div_iff₀ logpos]
  apply le_of_mul_le_mul_right _ (by positivity : 0<(W:ℝ))
  calc
    (A:ℝ) * logb 2 n * W = A * W * logb 2 n := by ring
    _ ≤ ((length n r p : ℝ)+W)*logb 2 n := by gcongr
    _ ≤ (2*L+(W:ℝ))*logb 2 n := by gcongr
    _ = 2*L*logb 2 n + W*logb 2 n := by ring
    _ ≤ 2*L*(C*W) + W*L := by
      have lp := logpos.trans_le z
      gcongr
    _ = (2*C+1)*L*W := by ring

theorem lower {T : Tree (Output p r n m)} {Q : List ℕ}
    (hn : 2≤n) (hp : 2≤p) (hr : 0<r) (hm : 0<m) (hw : 0<W) (hc : 0<C)
    (short : (W:ℝ) ≤ C*logb 2 n) (long : logb 2 n ≤ C*W)
    (good : Good hp hr hm W Q T) :
    target n r p/C ≤ ((trace T).length : ℝ) :=
  (cost hn hp hr hw hc short long).1.trans (Nat.cast_le.mpr (forced hw good))

end

end ThinMatmul.WordRAM.Input
