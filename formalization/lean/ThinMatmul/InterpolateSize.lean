import ThinMatmul.InterpolateOneBatch

/-!
# The prescribed number of base-2^k digits

If s ≤ k^8 and the returned digit has length at most 2^(21k),
the square test needs at most 2^(165k) copies. The bound covers
both choices of length in Appendix D of the finite formula companion since ceil(log₂ k) ≤ k.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel
universe u
variable {K : Type u} [Field K] {a b c r d s m n p I V k : Nat}

def digits (w : Labels s) (k : Nat) := (typeWords w).length.log2 / k

theorem digit_room (w : Labels s) (k : Nat) :
    (2^k)^(digits w k) ≤ (typeWords w).length := by
  have mem : w ∈ typeWords w := ((type_words w).2.2 w).mpr (List.Perm.refl _)
  rw [← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le ..))
    (Nat.log2_self_le (Nat.ne_of_gt (List.length_pos_of_mem mem)))

theorem digits_le (w : Labels s) (k : Nat) : k * digits w k ≤ 2*s := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul,Nat.pow_mul]
  exact Nat.le_trans (digit_room w k) (type_words w).2.1

theorem copy_growth (pos : 0 < k) (short : s ≤ k^8)
    (small : n ≤ 2^(21*k)) (w : Labels s) :
    T (digits w k) (2^k) n ≤ 2^(165*k) := by
  have jd : digits w k ≤ 2^(1+8*k) := by
    have h : digits w k ≤ k * digits w k := by
      simpa using Nat.mul_le_mul_right (digits w k) pos
    apply Nat.le_trans (Nat.le_trans h (digits_le w k))
    rw [Nat.pow_add,Nat.mul_comm 8 k,Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_trans short
      (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _))
  have M : max (2^k) n ≤ 2^(21*k) :=
    Nat.max_le.mpr ⟨Nat.pow_le_pow_right (by decide) (by omega),small⟩
  have h : 8*digits w k*(max (2^k) n)^2 ≤ 2^(4+50*k) := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 jd) (Nat.pow_le_pow_left M 2))
    rw [show 8 = 2^3 by decide,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap : 8*digits w k*(max (2^k) n)^2+1 ≤ 2^(55*k) :=
    Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (by omega))
  apply Nat.le_trans (T_bounds ..).2
  rw [show 165*k = 55*k*3 by omega, Nat.pow_mul]
  exact Nat.pow_le_pow_left cap _

/-- The coefficient identity and the numerical bounds for companion Lemma D.1.
    Here p+1 denotes the original dot size, and a+1 the held length. -/
theorem batch (I V : Nat) (hp : 0 < p)
    (size : (p+1)*r = b+c+a) (pos : 0 < k) (short : s ≤ k^8)
    (small : n ≤ 2^(21*k)) (q : Fin (2^k+n-1) → K) (distinct : Function.Injective q)
    (w : Labels s) :
    let d := digits w k
    let m := 2^k
    ∃ S : Selection w d m,
      1 ≤ T d m n ∧ T d m n ≤ 2^(165*k) ∧
      copyCount I d m n * (evaluations d m n).length ≤ I ∧
      dotCount V p s * (p+1)^s ≤ V ∧
      (outputs I d m n).Nodup ∧
      (outputs I d m n).length = m^d * (I / (T d m n * (m+n-1)^d)) ∧
      (returned V d n hp w).Nodup ∧
      (returned V d n hp w).length = V / (p+1)^s * n^d * p^((List.ofFn w).count 0) ∧
      ∀ (t : Fin s → Fin (a+1)) (X Y : Fin s → Nat),
        (∀ i, X i < sourceLength a b c (w i)) →
        (∀ i, Y i < targetLength a b c (w i)) →
      ∀ (x h z : OutputCopy I d m n) (y u : OutputDot V p s d n),
        y ∈ returned V d n hp w → u ∈ returned V d n hp w →
        S.run b c r q t X Y x h z y u =
          if x=h ∧ h=z ∧ y=u then convolutionBlocks w t X Y else 0 := by
  obtain ⟨S,lo,_,rest⟩ := exact_batch I V hp size q distinct w (digit_room w k)
  exact ⟨S,lo,copy_growth pos short small w,rest⟩

end ThinMatmul.Interpolate
