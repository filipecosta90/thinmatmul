import Std

/-!
# Counting the rows kept by a scan

We enumerate all words, counting positions in the alphabet even when two
letters have identical values. The weight estimate works over an ordered
commutative semiring. Integer weights suffice for the marked-row bounds.
-/

namespace ThinMatmul.WeightedRows

open Lean.Grind Std
attribute [local instance] Semiring.natCast

universe u v
variable {I : Type u}

/-- The row indices of the d-fold tensor power of a matrix with rows L. -/
def words (L : List I) : Nat → List (List I)
  | 0 => [[]]
  | d+1 => L.flatMap fun x => (words L d).map (x :: ·)

theorem mem_words (L w : List I) (d : Nat) :
    w ∈ words L d ↔ w.length = d ∧ ∀ x ∈ w, x ∈ L := by
  induction d generalizing w with
  | zero => simp [words]; grind
  | succ d ih =>
    cases w with
    | nil => simp [words, List.mem_flatMap]
    | cons a w =>
      simp only [words, List.mem_flatMap, List.mem_map, ih, List.cons.injEq,
        List.length_cons, List.mem_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨_, ha, _, ⟨hl, hw⟩, rfl, rfl⟩
        exact ⟨hl, by grind⟩
      · rintro ⟨hl, hw⟩
        exact ⟨a, hw a (.inl rfl), w, ⟨hl, fun x h => hw x (.inr h)⟩, rfl, rfl⟩

theorem words_nodup (L : List I) (h : L.Nodup) (d : Nat) :
    (words L d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words]
    generalize words L d = ws at ih ⊢
    induction L with
    | nil => simp
    | cons x xs step =>
      rw [List.nodup_cons] at h
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, step h.2, ?_⟩
      · simpa [List.Nodup, List.pairwise_map] using ih
      · intro a ha b hb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, hy, hyb⟩ := List.mem_flatMap.mp hb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hyb
        grind

section Weights

variable {A : Type v} [CommSemiring A]

def weight (w : I → A) (xs : List I) : A := (xs.map w).prod

private theorem sum_append (xs ys : List A) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp [AddCommMonoid.zero_add]
  | cons x xs ih => simp [ih, Semiring.add_assoc]

private theorem mass_cons (w : I → A) (x : I) (ws : List (List I)) :
    ((ws.map (x :: ·)).map (weight w)).sum = w x * (ws.map (weight w)).sum := by
  induction ws with
  | nil => simp [Semiring.mul_zero]
  | cons a ws ih =>
    simp only [List.map_cons, List.sum_cons, ih, Semiring.left_distrib]
    rfl

private theorem mass_step (w : I → A) (L : List I) (ws : List (List I)) :
    ((L.flatMap fun x => ws.map (x :: ·)).map (weight w)).sum =
      (L.map w).sum * (ws.map (weight w)).sum := by
  induction L with
  | nil => simp [Semiring.zero_mul]
  | cons x L ih =>
    rw [List.flatMap_cons, List.map_append, sum_append, ih, mass_cons,
      List.map_cons, List.sum_cons, Semiring.right_distrib]

/-- Total weight factors as the d-th power of the one-letter weight sum. -/
theorem word_mass (w : I → A) (L : List I) (d : Nat) :
    ((words L d).map (weight w)).sum = (L.map w).sum ^ d := by
  induction d with
  | zero => simp [words, weight, Semiring.pow_zero, Semiring.add_zero]
  | succ d ih =>
    rw [words, mass_step, ih, Semiring.pow_succ, CommSemiring.mul_comm]

variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

private theorem weight_nonneg (w : I → A) (hw : ∀ x, 0 ≤ w x) (xs : List I) :
    0 ≤ weight w xs := by
  induction xs with
  | nil => exact Std.le_of_lt OrderedRing.zero_lt_one
  | cons x xs ih =>
    change 0 ≤ w x * weight w xs
    have hx := hw x
    by_cases h : w x = 0
    · rw [h, Semiring.zero_mul]; exact Std.le_refl _
    by_cases h' : weight w xs = 0
    · rw [h', Semiring.mul_zero]; exact Std.le_refl _
    have hmul := OrderedRing.mul_lt_mul_of_pos_left (a := 0) (b := weight w xs)
      (c := w x) (by grind) (by grind)
    rw [Semiring.mul_zero] at hmul
    exact Std.le_of_lt hmul

/-- Lemma A.1, weight argument. Give each row weight exp(score) and set
T = exp(γd) for the requested rows, or T = 1 for the surviving prefixes. -/
theorem count_by_weight (w : I → A) (hw : ∀ x, 0 ≤ w x)
    (L : List I) (d : Nat) (keep : List I → Bool) (T : A)
    (high : ∀ xs ∈ words L d, keep xs → T ≤ weight w xs) :
    (((words L d).countP keep : Nat) : A) * T ≤ (L.map w).sum ^ d := by
  rw [← word_mass]
  generalize words L d = ws at *
  induction ws with
  | nil => simp [Semiring.natCast_zero, Semiring.zero_mul, Std.le_refl]
  | cons x ws ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons]
    have h := ih fun y hy => high y (List.mem_cons_of_mem x hy)
    split
    next hx =>
      have hx' := high x (by simp) hx
      rw [Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul,
          Semiring.add_comm (weight w x)]
      exact OrderedAdd.add_le_add h hx'
    next =>
      rw [Nat.add_zero]
      simpa [AddCommMonoid.zero_add] using OrderedAdd.add_le_add (weight_nonneg w hw x) h

end Weights


/-- Ordinary letters have weight r and marked letters have weight m. -/
private def charge (mark : I → Bool) (m r : Nat) (x : I) : Nat :=
  if mark x then m else r

private theorem letter_mass (mark : I → Bool) (m r : Nat) (L : List I) :
    (L.map (charge mark m r)).sum =
      L.countP mark * m + L.countP (fun x => !mark x) * r := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases h : mark x <;>
      simp [List.sum_cons, ih, charge, h, Nat.add_mul] <;> grind

private theorem charge_identity (mark : I → Bool) (m r : Nat) (w : List I) :
    weight (charge mark m r) w * r ^ (w.countP mark) =
      m ^ (w.countP mark) * r ^ w.length := by
  induction w with
  | nil => simp [weight]
  | cons x xs ih =>
    change charge mark m r x * weight (charge mark m r) xs * _ = _
    cases h : mark x <;>
      simp only [charge, h, Bool.false_eq_true, ite_false, ite_true, List.countP_cons,
        Nat.add_zero, Nat.pow_succ, List.length_cons] <;> grind

/-- Common integral form of both counting bounds in the earlier marked-row lemma.
There are m ordinary letters and r marked ones. For a threshold t the
inequality on powers avoids both division and nonintegral exponents. -/
theorem marked_bound (L : List I) (mark : I → Bool) {m r d t b : Nat}
    (ordinary : L.countP (fun x => !mark x) = m) (marked : L.countP mark = r)
    (few : r ≤ m) (gap : (2*b)^d * r^t ≤ m^t) :
    (words L d).countP (fun w => decide (t ≤ w.countP mark)) * b^d ≤ m^d := by
  let keep := fun w : List I => decide (t ≤ w.countP mark)
  by_cases hr : r = 0
  · -- No marked letters. A retained word forces t = 0.
    have hnone := List.countP_eq_zero.mp (marked.trans hr)
    have hm : L.length = m := by
      rw [← ordinary]
      exact (List.countP_eq_length.mpr (by simpa using hnone)).symm
    have hi : ∀ w ∈ words L d, keep w → b^d ≤ weight (fun _ => 1) w := by
      intro w hw hkeep
      have hz : w.countP mark = 0 :=
        List.countP_eq_zero.mpr fun x hx => hnone x (((mem_words L w d).mp hw).2 x hx)
      have ht : t = 0 := by simpa [keep, hz] using hkeep
      have hbd : b^d ≤ (2*b)^d := Nat.pow_le_pow_left (by omega) d
      have hsmall := Nat.le_trans hbd (by simpa [ht] using gap : (2*b)^d ≤ 1)
      simpa [weight, List.map_const', List.prod_replicate_nat] using hsmall
    have h := count_by_weight (fun _ => (1 : Nat)) (fun _ => Nat.zero_le 1) L d keep (b^d) hi
    simp [List.map_const', List.sum_replicate_nat, hm] at h
    exact h
  have hrpos := Nat.pos_of_ne_zero hr
  -- Clearing r^k gives an exact weight identity for a word with k marks.
  have hi : ∀ w ∈ words L d, keep w → (2*r*b)^d ≤ weight (charge mark m r) w := by
    intro w hw hkeep
    have hwlen := ((mem_words L w d).mp hw).1
    have ht : t ≤ w.countP mark := of_decide_eq_true hkeep
    let k := w.countP mark
    have gap' : (2*b)^d * r^k ≤ m^k := by
      have h := Nat.mul_le_mul gap (Nat.pow_le_pow_left few (k-t))
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le ht] at h
      exact h
    apply Nat.le_of_mul_le_mul_right (c := r^k) _ (Nat.pow_pos hrpos)
    change _ ≤ weight (charge mark m r) w * r^(w.countP mark)
    rw [charge_identity, hwlen, Nat.mul_right_comm 2 r b, Nat.mul_pow (2*b),
        Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ gap'
  have h := count_by_weight (charge mark m r) (fun _ => Nat.zero_le _) L d keep ((2*r*b)^d) hi
  rw [letter_mass, ordinary, marked, show r*m + m*r = 2*r*m by grind,
      Nat.mul_pow (2*r) b, Nat.mul_pow (2*r) m, ← Nat.mul_assoc, Nat.mul_right_comm] at h
  rw [Nat.mul_comm ((2*r)^d) (m^d)] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by omega : 0 < 2*r))

theorem requested_rows (L : List I) (mark : I → Bool) {m r d t : Nat}
    (ordinary : L.countP (fun x => !mark x) = m) (marked : L.countP mark = r)
    (few : r ≤ m) (gap : 16^d * r^t ≤ m^t) :
    (words L d).countP (fun w => decide (t ≤ w.countP mark)) * 8^d ≤ m^d :=
  marked_bound L mark ordinary marked few gap

/-- Counting by final score bounds every set of prefixes a scan retains. -/
theorem surviving_prefixes (L : List I) (mark : I → Bool) {m r j t : Nat}
    (ordinary : L.countP (fun x => !mark x) = m) (marked : L.countP mark = r)
    (few : r ≤ m) (gap : 4^j * r^t ≤ m^t) :
    (words L j).countP (fun w => decide (t ≤ w.countP mark)) * 2^j ≤ m^j :=
  marked_bound L mark ordinary marked few gap

-- Both weight cutoffs hold at equality in these examples.
example : (words (List.range 17) 2).countP
    (fun w => decide (2 ≤ w.countP (fun i => i == 16))) * 8^2 ≤ 16^2 :=
  requested_rows _ _ (m := 16) (r := 1) (by decide) (by decide) (by decide) (by decide)

example : (words (List.range 17) 2).countP
    (fun w => decide (1 ≤ w.countP (fun i => i == 16))) * 2^2 ≤ 16^2 :=
  surviving_prefixes _ _ (m := 16) (r := 1) (by decide) (by decide) (by decide) (by decide)

-- The absence of marked rows and the empty tensor power are both allowed.
example : (words [0, 1] 3).countP (fun w => decide (1 ≤ w.countP (fun _ => false))) * 8^3 ≤ 2^3 :=
  requested_rows _ _ (m := 2) (r := 0) (by decide) (by decide) (by decide) (by decide)

example : (words ([] : List Nat) 0).countP
    (fun w => decide (0 ≤ w.countP (fun _ => false))) * 8^0 ≤ 0^0 :=
  requested_rows _ _ (m := 0) (r := 0) (by decide) (by decide) (by decide) (by decide)

end ThinMatmul.WeightedRows

