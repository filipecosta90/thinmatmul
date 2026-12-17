import ThinMatmul.WindowScoreGrades

/-!
The cap is a multiple of the cutoff gap. This avoids any lower
bound on the gap when building a packet code. For the cost of
powers above one, a gap at least one halves the shifted mass.
-/
namespace ThinMatmul.WindowScore
open Lean.Grind Std GradedMoments WeightedScan BlockVariance
attribute [local instance] Semiring.natCast
universe v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [OrderedRing A] {N τ d m : Nat} {γ : A}

theorem gap_large (hn : 0 < N) (hd : N^2 ≤ d) : 1 ≤ gap A N d := by
  have e := normalize_gap (A:=A) hn d
  have h := OrderedRing.natCast_le_natCast_of_le (R:=A) _ _ hd
  rw [Nat.pow_two,Semiring.natCast_mul] at h
  have p := ReaderSwap.cast_pos (A:=A) hn
  apply Classical.byContradiction
  intro bad
  have z := OrderedRing.mul_lt_mul_of_pos_right
    (OrderedRing.mul_lt_mul_of_pos_right (show gap A N d < 1 by grind) p) p
  grind

theorem few (E : Exponential A) (localExp : LocalBounds E) (large : 1 ≤ γ) (m t : Nat) :
    1 < t → (m:A)*E.e (-γ)*2 ≤ (m:A) := by
  intro _
  have e := localExp.lower 1 (by grind) (Std.le_refl _)
  have bound : 2 ≤ E.e γ := Std.le_trans (by grind : 2 ≤ E.e 1) (E.mono large)
  have low := OrderedRing.mul_le_mul_of_nonneg_left bound (E.nonneg (-γ))
  rw [← E.add,show -γ+γ = 0 by grind,E.zero] at low
  have up := OrderedRing.mul_le_mul_of_nonneg_left low
    (show 0 ≤ (m:A) from OrderedRing.natCast_nonneg)
  rwa [← Semiring.mul_assoc,Semiring.mul_one] at up

theorem scaled {S : Type} (hn : 0 < N) (ht : 0 < τ) (hd : 0 < d)
    (f : S → A) (z : S) (bound : Within m (f z)) (sign : Bool) :
    Cutoff.score (fun i => scale A N τ * f i) (gap A N d) sign z ≤
      ((N*m+1:Nat):A) * gap A N d := by
  have pos := Window.Split.gap_pos (A:=A) hn hd
  have h := normalize (A:=A) hn ht
  have g := normalize_gap (A:=A) hn d
  have p := ReaderSwap.cast_pos (A:=A) hn
  have q := ReaderSwap.cast_pos (A:=A) ht
  have large : (m:A) ≤ ((N*m:Nat):A) * gap A N d * (N:A) * (τ:A) := by
    have nat : m ≤ m*d*τ :=
      Nat.le_trans (Nat.le_mul_of_pos_right m hd) (Nat.le_mul_of_pos_right _ ht)
    have e := OrderedRing.natCast_le_natCast_of_le (R:=A) _ _ nat
    simp only [Semiring.natCast_mul] at e ⊢
    rw [← g] at e
    exact Std.le_trans e (by grind)
  have keep : Cutoff.signed (fun i => scale A N τ * f i) sign z ≤
      ((N*m:Nat):A) * gap A N d := by
    have lim : Cutoff.signed (fun i => scale A N τ * f i) sign z * (N:A) * (τ:A)
        ≤ (m:A) := by
      have a : scale A N τ * f z * (N:A) * (τ:A) = f z := by
        calc
          _ = (scale A N τ * (N:A) * (τ:A)) * f z := by grind
          _ = _ := by rw [h,Semiring.one_mul]
      unfold Cutoff.signed Within at *
      split <;> grind
    apply Classical.byContradiction
    intro bad
    have z' := OrderedRing.mul_lt_mul_of_pos_right
      (OrderedRing.mul_lt_mul_of_pos_right
        (show ((N*m:Nat):A) * gap A N d <
          Cutoff.signed (fun i => scale A N τ * f i) sign z by grind) p) q
    grind
  rw [Cutoff.score,Semiring.natCast_succ]
  grind

end ThinMatmul.WindowScore
