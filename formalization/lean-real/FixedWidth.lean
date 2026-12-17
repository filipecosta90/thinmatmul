import FixedExact
/-! Size of the common modulus and one-lane presentation. Use a
positive bound H also for the zero input. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
namespace ThinMatmul.WordRAM.Fixed
open PackedRam (width lanes rowOrder times matrix)
open PackedRam.Integer (bits bits_bound room recover magnitude center map_rows)
open Straight (Grid)
open Signed (coeff encodeInt)
variable {n m d e f a b c v H C h k W L D t : ℕ}

variable {J : ℕ}

theorem split (hn : 65537 ≤ n) :
    0 < measured n n ∧ 2^(16*measured n n) ≤ n ∧ n ≤ 2^(32*measured n n) := by
  have h₁ : n-1 ≠ 0 := by omega
  have h₂ : n ≠ 0 := by omega
  have l : 16 ≤ (n-1).log2 := (Nat.le_log2 h₁).mpr (by norm_num;omega)
  have u : (n-1).log2 ≤ n.log2 :=
    (Nat.le_log2 h₂).mpr ((Nat.log2_self_le h₁).trans (by omega))
  unfold measured
  refine ⟨by omega, ?_, ?_⟩
  · exact (Nat.pow_le_pow_right (by decide) (show 16*min n.log2 ((n-1).log2/16)
      ≤ n.log2 by omega)).trans (Nat.log2_self_le h₂)
  · have up := Nat.lt_log2_self (n:=n-1)
    exact (show n ≤ 2^((n-1).log2+1) by omega).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem size (hn : 65537 ≤ n) (small : H ≤ n^J) :
    bits (2*n) H ≤ (35+64*J)*measured n n := by
  obtain ⟨pos,_,up⟩ := split hn
  have scale : 2*n ≤ 2^(32*measured n n + 1) := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_right _ up
  have mag := small.trans (Nat.pow_le_pow_left up J)
  rw [← pow_mul] at mag
  apply (bits_bound scale mag).trans
  rw [add_mul,mul_assoc 64]
  nlinarith

theorem measure (hn : 2 ≤ n) (hh : 0 < H) (small : H ≤ n^J) :
    modulus n H ≤ n^(4+2*J) := by
  have h₀ : 4*n*H^2 ≠ 0 := by positivity
  have eq : modulus n H = 2^((4*n*H^2).log2+1) := by
    unfold modulus bits;rw [show 2*(2*n)=4*n by omega]
  have l : 8 ≤ n^3 := (show 8 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hn 3)
  calc
    _ ≤ 4*n*H^2*2 := by rw [eq,pow_succ]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le h₀)
    _ = 8 * n * H^2 := by ring
    _ ≤ n^3*n*(n^J)^2 := by gcongr
    _ = _ := by rw [← pow_succ,← pow_mul,mul_comm J,← pow_add]

theorem span (n H : ℕ) :
    lengthBits 0 (Monic.data (legal n H)) = bits (2*n) H := by
  rw [Monic.data,len_cons,len_nil,add_zero,Digit.span,add_zero]
  exact Signed.width_pow (by unfold bits;omega)

theorem single (hn : 0<n) (hh : 0<H) :
    lanes (measured n n) (lengthBits 0 (Monic.data (legal n H))) = 1 := by
  have h : n < modulus n H :=
    (Nat.le_trans (show n ≤ 4*n by omega)
       (Nat.le_mul_of_pos_right _ (show 0<H^2 by positivity))).trans_lt (least n H).1
  have le := (Nat.log2_lt hn.ne').mpr h
  rw [span]
  unfold PackedRam.lanes measured
  exact max_eq_left (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0<bits (2*n) H)).mpr (by omega)))

theorem cardinality (n H : ℕ) : volume (Monic.data (legal n H)) = modulus n H := by
  simp [volume, Monic.data]

end ThinMatmul.WordRAM.Fixed
