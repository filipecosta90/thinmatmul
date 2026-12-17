import FullTransfer
import GapUniform
import IntegerChoicePrincipal

/-! Integer forms of the scales used by the three-level thin construction.
An area W encodes the real size x = log₂ W / 2. The integer denominator
D is chosen once for the whole compact interval of aspect ratios. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Cascade Real Population
open ShortListScale (Φ)
variable {L D n N W a b w : ℕ} {x : ℝ}

def base (n : ℕ) := n*(r n*ell n)

def divisor (L D n : ℕ) := 2*(n+L*((r n*ell n)*ell n)+D)

def depth (L D n W : ℕ) := W.log2 / divisor L D n

def child (n : ℕ) := Nat.findGreatest (fun u => u^3 ≤ n^2) n

theorem child_eq (hn : 0 < n) : child n = s n := by
  have a := cube n
  refine Nat.le_antisymm ?_ (Nat.le_findGreatest (below hn) (by exact_mod_cast a))
  have e : (child n)^3 ≤ n^2 := Nat.findGreatest_spec (P:=fun u => u^3 ≤ n^2)
      (show 0 ≤ n by omega) (by simp)
  apply Nat.le_floor
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num
  exact_mod_cast e

theorem scales (L D n : ℕ) :
    (divisor L D n:ℝ) = 2*((n:ℝ)+L*ShortListScale.scale n+D) := by
  unfold divisor ShortListScale.scale BlockVariance.sigma
  push_cast
  ring

theorem log2_of_volume (hw : vol x = W) (p : 0 < W) (m : ℕ) :
    m ≤ W.log2 ↔ (m:ℝ) ≤ 2*x := by
  have e : m ≤ W.log2 ↔ 2^m ≤ W := by
    constructor
    · intro a
      exact (Nat.pow_le_pow_right (by decide) a).trans (Nat.log2_self_le p.ne')
    intro a
    by_contra! h
    exact (Nat.lt_log2_self (n:=W)).not_ge ((Nat.pow_le_pow_right (by decide) h).trans a)
  rw [e,← Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2),Real.rpow_natCast]
  change (2:ℕ)^m ≤ W ↔ (2:ℝ)^m ≤ vol x
  rw [hw]
  exact_mod_cast Iff.rfl

theorem depth_eq (hn : 0 < n) (hw : vol x = W) (p : 0 < W) :
    depth L D n W = SharpBoundary.quotient L D n x := by
  have dp : 0 < divisor L D n := by unfold divisor; positivity
  have gp : 0 < (n:ℝ) + L*ShortListScale.scale n + D := by
    have a : 0 < (divisor L D n:ℝ) := by positivity
    rw [scales] at a
    linarith
  have xp : 0 ≤ x := by
    have a := (log2_of_volume hw p 0).mp (Nat.zero_le _)
    push_cast at a
    linarith
  have eq (i : ℕ) : i ≤ depth L D n W ↔ i ≤ SharpBoundary.quotient L D n x := by
    rw [depth,SharpBoundary.quotient,Nat.le_div_iff_mul_le dp,
      log2_of_volume hw p,Nat.le_floor_iff (div_nonneg xp gp.le),le_div_iff₀ gp,
      Nat.cast_mul,scales]
    constructor <;> intro h <;> linarith only [h]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

def root (a b W : ℕ) := Nat.findGreatest (fun i => i^b < W^a) W + 1

theorem root_eq (hb : 0 < b) (ha : a ≤ b) (hw : vol x = W) (p : 0 < W) :
    root a b W = side (2*((a:ℝ)/b)) x := by
  let y := (2:ℝ)^(2*((a:ℝ)/b)*x)
  have yp : 0 < y := by unfold y; positivity
  have eq : y^b = (W:ℝ)^a := by
    have z : (0:ℝ)<b := by positivity
    rw [← hw,vol,← rpow_mul_natCast (by norm_num)]

    rw [← rpow_mul_natCast (by norm_num)]
    congr 1
    field_simp
  have law (i : ℕ) : i^b < W^a ↔ i < ⌈y⌉₊ := by
    rw [← Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_pow,← eq,
      pow_lt_pow_iff_left₀ (by positivity) yp.le hb.ne',Nat.lt_ceil]
  have cap : W^a ≤ W^b := Nat.pow_le_pow_right p ha
  let k := Nat.findGreatest (fun i => i^b < W^a) W
  have le : k < ⌈y⌉₊ := (law k).mp (Nat.findGreatest_spec (P:=fun i => i^b < W^a)
    (show 0 ≤ W by omega) (by rw [zero_pow hb.ne']; positivity))
  have fit : ⌈y⌉₊ ≤ W := le_of_not_gt fun h => cap.not_gt ((law W).mpr h)
  have pos : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr yp
  have high : ⌈y⌉₊-1 ≤ k :=
    Nat.le_findGreatest (by omega : ⌈y⌉₊-1 ≤ W) ((law _).mpr (by omega))
  change k+1 = ⌈y⌉₊
  omega

end ThinMatmul.IntegerScale
