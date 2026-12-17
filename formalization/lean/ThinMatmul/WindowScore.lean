import ThinMatmul.WindowScoreScale

/-!
The same packet capacity and hence the same marked rows can be
used for all bands of all stages in the block. This pointwise
bound does not require any flatness or variance assumptions.
-/
namespace ThinMatmul.BlockVariance.Reader.Stage
open Lean.Grind Std GradedMoments WeightedScan WindowShear WindowScore
open Layer (Bias)
open WindowPower (Tape)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
  [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N d k : Nat} {l : List (Reader K N)}

def scoreFactor (l : List (Reader K N)) := N*((moves l).length+l.length)+1

theorem scoreFactor_pos (l : List (Reader K N)) : 0 < scoreFactor l := Nat.succ_pos _

theorem scoreFactor_bound {b : Nat} (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands)) (few : l.length ≤ 2*d) :
    scoreFactor l ≤ N*(4*d*2^b*k^2+2*d)+1 := by
  rw [scoreFactor,same.length_eq]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.le_trans (block_size ..) (Nat.mul_le_mul_left _ short)) few))

theorem scoreFactor_poly {b : Nat} (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands)) (few : l.length ≤ 2*d)
    (hn : 2 ≤ N) (hd : d ≤ N^5) (level : 2^b ≤ N) (window : k ≤ N) :
    scoreFactor l ≤ N^12 := by
  have pos : 0 < N := by omega
  have main : 4*d*2^b*k^2 ≤ 4*N^8 := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hd) level)
      (Nat.pow_le_pow_left window 2))
    rw [show 8 = (5+1)+2 by decide,Nat.pow_add,Nat.pow_succ N 5]
    exact Nat.le_of_eq (by ac_rfl)
  have extra : 2*d ≤ 2*N^8 :=
    Nat.mul_le_mul_left _ (Nat.le_trans hd (Nat.pow_le_pow_right pos (by decide)))
  apply Nat.le_trans (scoreFactor_bound bands short same few)
  have middle : N*(4*d*2^b*k^2+2*d) ≤ 6*N^9 := by
    rw [Nat.pow_succ N 8,Nat.mul_comm N,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have top : 8*N^9 ≤ N^12 := by
    rw [show 12 = 3+9 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 3)
  have : 0 < N^9 := Nat.pow_pos pos
  omega

theorem cap_large (l : List (Reader K N)) (hn : 0 < N) (hd : 0 < d) :
    gap A N d ≤ (scoreFactor l:A) * gap A N d := by
  have ge := OrderedRing.natCast_le_natCast_of_le (R:=A) 1 (scoreFactor l) (scoreFactor_pos l)
  rw [Semiring.natCast_one] at ge
  have e := OrderedRing.mul_le_mul_of_nonneg_right ge
    (Std.le_of_lt (Window.Split.gap_pos (A:=A) hn hd))
  rwa [Semiring.one_mul] at e

variable (bias : Bias A) (h : Nat) (hn : 2 ≤ N) (ws : List (Stage l)) (hk : 0 < k)

theorem grade_bound :
    ∀ b ∈ intervals bias h hn ws hk, ∀ z, Within ((moves l).length+l.length) (b.grade z) := by
  apply Tape.interval_scores _ _ _ (fun _ g => ∀ z, Within ((moves l).length+l.length) (g z))
  · intro z
    exact (outer l (observe (h+1) (roots l) z)).raise (Nat.le_add_right ..)
  · intro c hc a ha z
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
    exact (varied bias h (roots l) w.choice (Window.Split.fit hn) a ha z).raise
      (by rw [roots,List.length_map]; omega)

theorem score_cap (hd : 0 < d) :
    ∀ b ∈ intervals bias h hn ws hk, ∀ sign z,
      Cutoff.score (b.z N) (gap A N d) sign z ≤ (scoreFactor l:A) * gap A N d := by
  intro b hb sign z
  exact scaled (by omega) b.positive hd b.grade z (grade_bound bias h hn ws hk b hb z) sign

end ThinMatmul.BlockVariance.Reader.Stage
