import Std

/-!
# Successful cyclic scans

The shared-scan argument of Lemma A.1 and the marked-row instance in the earlier marked-row lemma.
Scores may be negative. We work in an arbitrary linearly ordered commutative
ring. We use a finite window of partial sums in place of an infinite suffix
minimum, so the only search in a scan is through one period.
-/

namespace ThinMatmul.CyclicScans

open Lean.Grind Std
attribute [local instance] Semiring.natCast

universe u
variable {A : Type u} [CommRing A]

/-- Sum the first n entries of a stream, including positions 0 through n - 1. -/
def partialSum (s : Nat → A) : Nat → A
  | 0 => 0
  | n+1 => partialSum s n + s n

theorem partialSum_add (s : Nat → A) (i k : Nat) :
    partialSum s (i+k) = partialSum s i + partialSum (fun j => s (i+j)) k := by
  induction k with
  | zero => simp [partialSum, Semiring.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, partialSum, ih, partialSum, Semiring.add_assoc]

/-- Entries 0 to d-1 specify the word. The scores of the earlier marked-row lemma are rescaled
by η to avoid division. -/
def markedScore (η : A) (mark : Nat → Bool) (d i : Nat) : A :=
  (if mark (i % d) then 2 else 0) - η

theorem marked_sum (η : A) (mark : Nat → Bool) (d n : Nat) (hn : n ≤ d) :
    partialSum (markedScore η mark d) n =
      ((List.range n).countP mark : A) * 2 - (n : A) * η := by
  induction n with
  | zero => simp [partialSum]; grind
  | succ n ih =>
    rw [partialSum, ih (by omega), List.range_succ, List.countP_append, List.countP_singleton]
    unfold markedScore
    rw [Nat.mod_eq_of_lt (by omega : n < d)]
    split <;> grind

variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
  [DecidableLE A]

/-- The scan starting at i retains every prefix of length at most d. -/
def succeeds (s : Nat → A) (d i : Nat) : Bool :=
  (List.range (d+1)).all fun k => decide (partialSum s i ≤ partialSum s (i+k))

theorem succeeds_iff (s : Nat → A) (d i : Nat) :
    succeeds s d i = true ↔ ∀ k ≤ d, 0 ≤ partialSum (fun j => s (i+j)) k := by
  simp only [succeeds, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Nat.lt_succ_iff, partialSum_add s i]
  grind

/-- Count positions, including distinct starts giving identical rotations. -/
def starts (s : Nat → A) (d : Nat) : Nat :=
  (List.range d).countP (succeeds s d)

private theorem exists_minimum (S : Nat → A) (d : Nat) :
    ∃ m ≤ d, ∀ j ≤ d, S m ≤ S j := by
  induction d with
  | zero => exact ⟨0, by omega, by grind⟩
  | succ d ih =>
    obtain ⟨m, hm, h⟩ := ih
    by_cases hlast : S m ≤ S (d+1)
    · exact ⟨m, by omega, by grind⟩
    · exact ⟨d+1, by omega, by grind⟩

/-- Track a low point of the partial sums inside the moving window [i,i+d].
If the left endpoint is lost on a failed scan, a still lower point replaces it.
Each successful scan can raise our bound by at most R. -/
private theorem advance (s : Nat → A) (d : Nat) {R : A} (hR : 0 ≤ R)
    (cap : ∀ j, s j ≤ R) (m : Nat) (hm : m ≤ d) (i : Nat) :
    ∃ j, i ≤ j ∧ j ≤ i+d ∧ partialSum s j ≤ partialSum s m +
      ((List.range i).countP (succeeds s d) : A) * R := by
  induction i with
  | zero => refine ⟨m, by omega, by omega, ?_⟩; simp; grind
  | succ i ih =>
    obtain ⟨j, hlo, hhi, hj⟩ := ih
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases hscan : succeeds s d i = true
    · rw [ite_eq_left hscan, Semiring.natCast_succ]
      by_cases hji : j = i
      · subst j
        exact ⟨i+1, by omega, by omega, by rw [partialSum]; have := cap i; grind⟩
      · exact ⟨j, by omega, by omega, by grind⟩
    · rw [ite_eq_right hscan, Nat.add_zero]
      by_cases hji : j = i
      · subst j
        simp only [succeeds, List.all_eq_true, List.mem_range, decide_eq_true_eq,
          Nat.lt_succ_iff] at hscan
        obtain ⟨k, hk⟩ := Classical.not_forall.mp hscan
        have hk0 : k ≠ 0 := by grind
        exact ⟨i+k, by omega, by grind, by grind⟩
      · exact ⟨j, by omega, by omega, hj⟩

/-- For a d-periodic stream, the sum of one period is at most the number
of successful starting positions times the upper bound on any single score. -/
theorem period_le_starts (s : Nat → A) (d : Nat) {R : A} (hR : 0 ≤ R)
    (cap : ∀ j, s j ≤ R) (period : ∀ j, s (d+j) = s j) :
    partialSum s d ≤ (starts s d : A) * R := by
  obtain ⟨m, hm, hmin⟩ := exists_minimum (partialSum s) d
  obtain ⟨j, hlo, hhi, hj⟩ := advance s d hR cap m hm d
  have h := hmin (j-d) (by omega)
  have hshift := partialSum_add s d (j-d)
  rw [Nat.add_sub_of_le hlo, funext period] at hshift
  unfold starts
  grind

/-- Lemma A.1, cyclic coverage in division-free form. The lower bound on
the integer count is equivalently the ceiling of γd/R when R is positive. -/
theorem shared_scans (s : Nat → A) (d : Nat) {R γ : A} (hR : 0 < R)
    (cap : ∀ j, s j ≤ R) (period : ∀ j, s (d+j) = s j)
    (high : (d : A) * γ ≤ partialSum s d) :
    (d : A) * γ ≤ (starts s d : A) * R :=
  Std.le_trans high (period_le_starts s d (by grind) cap period)


/-- A positive total score gives a successful rotation, including the case
where the successful prefix crosses the end of the word. -/
theorem exists_start (s : Nat → A) (d : Nat) {R : A} (hR : 0 ≤ R)
    (cap : ∀ j, s j ≤ R) (period : ∀ j, s (d+j) = s j) (high : 0 < partialSum s d) :
    ∃ i < d, ∀ k ≤ d, 0 ≤ partialSum (fun j => s (i+j)) k := by
  have bound := period_le_starts s d hR cap period
  have hpos : 0 < starts s d := by
    apply Classical.byContradiction
    intro h
    have hzero : starts s d = 0 := by omega
    rw [hzero, Semiring.natCast_zero, Semiring.zero_mul] at bound
    grind
  obtain ⟨i, hi, hgood⟩ := List.countP_pos_iff.mp hpos
  exact ⟨i, List.mem_range.mp hi, (succeeds_iff s d i).mp hgood⟩

/-- The earlier marked-row lemma with the second bound proved in Appendix A. A word with
at least ηd marks admits at least ηd/2 distinct successful starting positions. -/
theorem marked_starts (η : A) (mark : Nat → Bool) (d : Nat) (hη : 0 ≤ η)
    (many : (d : A) * η ≤ ((List.range d).countP mark : A)) :
    (d : A) * η ≤ (starts (markedScore η mark d) d : A) * 2 := by
  apply shared_scans (γ := η)
  · grind
  · intro j
    unfold markedScore
    split <;> grind
  · intro j
    simp [markedScore, Nat.add_mod_left]
  · rw [marked_sum _ _ d d (by omega)]
    grind

-- A period with a negative initial segment and a single successful start.
example : starts (fun i => if i % 4 = 3 then (4 : Int) else -1) 4 = 1 := by decide
example : starts (markedScore (1/2 : Rat) (fun i => i == 0 || i == 2) 4) 4 = 2 := by decide +kernel
example : starts (markedScore (1 : Int) (fun _ => true) 5) 5 = 5 := by decide
example : starts (fun _ => (0 : Int)) 0 = 0 := by decide

end ThinMatmul.CyclicScans

