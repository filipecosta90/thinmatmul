import ThinMatmul.BlockVarianceDigits
import ThinMatmul.Dyadic

/-!
# A variance budget on the actual dyadic schedule

Reserve both first and second move digits at every visit, including
positions on which a root is held or already stopped. There are 2d
roots altogether, so one interval costs at most 4d in variance.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Std GradedMoments
open ThinMatmul.Dyadic (band visits stride)
attribute [local instance] Semiring.natCast
universe v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {b r k d l : Nat}

/-- One pair, with all possible splits. -/
def pairMoves (d : Nat) (q : Dyadic.Pair) : List Move :=
  List.replicate (2*d) ⟨q.u-2,false⟩ ++ List.replicate (2*d) ⟨q.u-2,true⟩

theorem pair_size (d : Nat) (q : Dyadic.Pair) : (pairMoves d q).length = 4*d := by
  simp [pairMoves]
  omega

theorem pair_coordinates (q : Dyadic.Pair) (valid : q.Valid)
    (m : Move) (h : m ∈ pairMoves d q) : m.n+1 = q.u := by
  have hu := valid.1
  rcases List.mem_append.mp h with h|h <;>
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h <;> simp [Move.n] <;> omega

theorem band_size (b r k d : Nat) :
    ((band b r k).flatMap (pairMoves d)).length = 4*d*k := by
  induction k generalizing b with
  | zero => simp [band]
  | succ k ih =>
    rw [band,List.flatMap_cons,List.length_append,pair_size,ih,Nat.mul_succ,Nat.add_comm]

theorem band_base (b r k : Nat) (hb : 0 < b) (hr : 0 < r) (m : Move)
    (h : m ∈ (band b r k).flatMap (pairMoves d)) : b ≤ m.n+1 := by
  induction k generalizing b with
  | zero => simp [band] at h
  | succ k ih =>
    rw [band,List.flatMap_cons] at h
    rcases List.mem_append.mp h with h|h
    · have z := pair_coordinates ⟨b+1,r⟩ ⟨by simp; omega,hr⟩ m h
      change m.n+1 = b+1 at z
      omega
    · exact Nat.le_trans (Nat.le_succ b) (ih _ (Nat.succ_pos b) h)

def interval (d l b : Nat) :=
  (band (visits b l) (stride b l) (visits b l)).flatMap (pairMoves d)

def blockMoves (d l : Nat) (bands : List Nat) := bands.flatMap (interval d l)

def bits (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] (moves : List Move) := (digits A moves).map Digit.bit

theorem interval_bound (d l b : Nat) : variance (bits A (interval d l b)) ≤ ((4*d:Nat):A) := by
  apply ReaderSwap.variance_interval (visits b l) _ (Dyadic.visits_pos b l)
  · simp only [bits,digits,List.length_map,interval,band_size,Nat.le_refl]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hy
    exact m.variance (band_base _ _ _ (Dyadic.visits_pos b l) (Dyadic.stride_pos b l) _ hm)

theorem bound_all (d l : Nat) (bands : List Nat) :
    variance (bits A (blockMoves d l bands)) ≤ ((4*d*bands.length:Nat):A) := by
  induction bands with
  | nil =>
    simp [blockMoves,bits,digits,variance,Semiring.natCast_zero,Std.le_refl]
  | cons b bands ih =>
    have h := OrderedAdd.add_le_add (interval_bound (A:=A) d l b) ih
    have e : bits A (blockMoves d l (b::bands)) =
        bits A (interval d l b) ++ bits A (blockMoves d l bands) := by
      simp only [bits,digits,blockMoves,List.flatMap_cons,List.map_append]
    rw [e,variance,List.map_append,append_sum,List.length_cons,Nat.mul_succ,
      Nat.add_comm _ (4*d),Semiring.natCast_add]
    exact h

theorem block_bound (d l : Nat) (bands : List Nat) (short : bands.length ≤ k^2) :
    variance (bits A (blockMoves d l bands)) ≤ (d:A)*((2*k:Nat):A)^2 := by
  apply Std.le_trans (bound_all d l bands)
  rw [← Semiring.natCast_pow,← Semiring.natCast_mul]
  apply OrderedRing.natCast_le_natCast_of_le
  refine Nat.le_trans (Nat.mul_le_mul_left _ short) ?_
  rw [Nat.mul_pow]
  exact Nat.le_of_eq (by rw [show 2^2 = 4 by decide]; ac_rfl)

theorem block_size (d l : Nat) (bands : List Nat) :
    (blockMoves d l bands).length ≤ 4*d*2^l*bands.length := by
  induction bands with
  | nil => simp [blockMoves]
  | cons b bands ih =>
    have h : (interval d l b).length ≤ 4*d*2^l :=
      Nat.le_trans (Nat.le_of_eq (band_size ..))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.min_le_right ..)))
    rw [blockMoves,List.flatMap_cons,List.length_append,List.length_cons,
      Nat.mul_succ (4*d*2^l),Nat.add_comm _ (4*d*2^l)]
    exact Nat.add_le_add h ih

end ThinMatmul.BlockVariance
