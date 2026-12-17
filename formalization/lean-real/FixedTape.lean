import FixedThin
import MeshColumns

/-! Execute the generated tape over one modular coordinate and use
the results four times, with the setup charge on every pass. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
namespace ThinMatmul.WordRAM.Fixed
open PackedRam (width lanes rowOrder times matrix)
open PackedRam.Integer (bits bits_bound room recover magnitude center map_rows)
open Straight (Grid)
open Signed (coeff encodeInt)
variable {n m d e f a b c v H C h k W L D t : ℕ}

open Real Filter Aspect Straight
variable {w x β B : ℝ} {J : ℕ} {Q : MM a b c}

def Wide (C h n m H k : ℕ) (Q : MM a b c) (fee : ℕ) (cost : ℝ) : Prop :=
  ∀ eq : DecidableEq Q.W,
    let u : Named a b c := ⟨Q,eq⟩
    Tape.read u.tape = some (machine Q) ∧ u.emit.Fits a b c ∧
    u.tape.length < 2^u.bits ∧ (∀ z ∈ u.tape, z < 2^u.bits) ∧
    ∀ W, capacity h C ≤ W → ∃ p : Chip (2*C), p.Small h ∧
      let l := Monic.data (legal n H)
      let L := u.charge fee fee + u.emit.elapsed p h 1 l.length a b c (k+3)
      (price n m L:ℝ) ≤ cost ∧ Computes n n m H
        (u.emit.amplify p W h 1 l.length (lengthBits 0 l) a b c (k+3) n n m [1])

theorem use_tape {z : ℝ}
    (meter : BoundaryMeter C h n n m k (Monic.data (legal n H)) Q D ((L:ℝ)*z))
    (n₂ : (n:ℝ)*n ≤ z) (nm : (n:ℝ)*m ≤ 2*z) :
    Wide C h n m H k Q D ((4*L+320:ℝ)*z) := by
  intro eq
  obtain ⟨read,fit,words,addresses,rest⟩ := meter eq
  refine ⟨read,fit,words,addresses,?_⟩
  intro W enough
  obtain ⟨p,small,cost,ok⟩ := rest W enough
  refine ⟨p,small,?_,?_⟩
  · dsimp only [price]
    push_cast at cost ⊢
    linarith
  · apply exact_product
    exact via_modulus (ok (coeff (legal n H))) rfl

theorem sides (hn : 65537 ≤ n) (lo : 1/2 ≤ β) (hw : 2 ≤ w) (hb : 1+β ≤ w) :
    let x := logb 2 n
    (side (1*x) = n) ∧
      (n:ℝ)*n ≤ (2:ℝ)^(w*x) ∧
      (n:ℝ)*side (β*x) ≤ 2*(2:ℝ)^(w*x) := by
  have hg : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  let x := logb 2 n
  have xp : 0 < x := logb_pos (by norm_num) hg
  have hx : (2:ℝ)^x = n := rpow_logb (by norm_num) (by norm_num) (by linarith)
  refine ⟨?_,?_,?_⟩
  · change side (1*x) = n
    rw [one_mul,side,hx,Nat.ceil_natCast]
  · change (n:ℝ)*n ≤ (2:ℝ)^(w*x)
    rw [← hx,← rpow_add (by norm_num : (0:ℝ)<2)]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  · calc
      (n:ℝ)*side (β*x) ≤ (2:ℝ)^x*2^(β*x+1) := by
        rw [hx]; exact mul_le_mul_of_nonneg_left (high_side (by nlinarith)) (by positivity)
      _ = 2*(2:ℝ)^((1+β)*x) := by
        rw [←rpow_add (by norm_num : (0:ℝ)<2),show x+(β*x+1)=(1+β)*x+1 by ring,
          rpow_add (by norm_num : (0:ℝ)<2),rpow_one,mul_comm]
      _ ≤ _ := by dsimp only [x] at *;gcongr;norm_num

end ThinMatmul.WordRAM.Fixed
