import ThinMatmul.PopulationInteger
import ThinMatmul.LayerStages

/-!
The numerical part of the fixed-exponent construction, including
all restored copies and cropping the width to the common side.
-/
namespace ThinMatmul.Population
open Lean.Grind ThinMatmul.Gains ThinMatmul.Construction ThinMatmul.FiniteCuts
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {n g a : Nat}

theorem loss_room (hn : 257 ≤ n) (hg : 1000 ≤ g) :
    baseBits n + lossBits n ≤ loss g (r n) n ∧
    3*baseBits n ≤ 2*loss g (r n) n ∧ widthBits n ≤ loss g (r n) n := by
  have h : 200000 ≤ constant g := by
    have e := Nat.mul_le_mul (show 2000 ≤ 2*g+2 by omega) (show 2000 ≤ 2*g+1 by omega)
    unfold constant
    omega
  have e := Nat.mul_le_mul_right (r n*n^8) h
  have q := weight_mesh n
  have b := loss_le_base hn
  unfold baseBits at b ⊢
  unfold loss widthBits
  rw [Nat.mul_assoc 8192,Nat.mul_assoc (constant g)]
  rw [Nat.mul_assoc 8192] at b
  omega

theorem product_room (L : Log K) (hn : 257 ≤ n) (hg : 1000 ≤ g) :
    terms n ≤ massX n * 2^loss g (r n) n := by
  have lower := (integer_volume L hn).2.2.2.1
  have budget := (loss_room hn hg).1
  rw [terms_eq,show 4*baseBits n+2*n^9 = (3*baseBits n+2*n^9)+baseBits n by omega,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_right _ lower)
  rw [Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Numerical interface of Layer.stages. The field extension itself
only enters through the separate degree bound. -/
theorem sizes (L : Log K) (hn : 257 ≤ n) (hg : 1000 ≤ g) (ha : a ≤ 2^(g*n^2*r n)) :
    Layer.Sizes n g (r n) a (copies n) (side n) (width n) (terms n) := by
  obtain ⟨hc,hs,_,lo,hi⟩ := integer_volume L hn
  obtain ⟨cw,hw⟩ := cropped_width L hn
  obtain ⟨b,q,w⟩ := loss_room hn hg
  refine ⟨hc,hs,?_,?_,cw,?_,product_room L hn hg,ha⟩
  · apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*n^9 ≤ 3*baseBits n+2*n^9 by omega))
    exact Nat.le_trans lo (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact Nat.le_trans hi (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.le_trans hw (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) w))

end ThinMatmul.Population
