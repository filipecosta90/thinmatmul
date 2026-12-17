import ThinMatmul.WeightedRows
import ThinMatmul.CyclicScans

/-!
# A finite scan budget for the earlier marked-row lemma

Write η = a/b with positive integers a,b. The hypothesis on the r extra
rows of a map on m inputs becomes 16^b * r^a ≤ m^a. This same condition
controls the requested rows and every intermediate scan level.
-/

namespace ThinMatmul.ScanCost
open ThinMatmul.WeightedRows

universe u
variable {I : Type u}

/-- This convention will only be used with positive denominators. -/
def cutoff (p q : Nat) := (p + q - 1) / q

theorem cutoff_le_iff {p q k : Nat} (hq : 0 < q) :
    cutoff p q ≤ k ↔ p ≤ k * q := by
  unfold cutoff
  rw [Nat.div_le_iff_le_mul hq]
  omega

/-- Raising the desired inequality to the positive power a clears the
fractional threshold. This argument includes the cases m = 0 and r = 0. -/
theorem power_gap {a b m r c j : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c^b * r^a ≤ m^a) :
    c^j * r^(cutoff (a*j) b) ≤ m^(cutoff (a*j) b) := by
  let t := cutoff (a*j) b
  have ht : a*j ≤ t*b := (cutoff_le_iff hb).mp (Nat.le_refl _)
  have hpow : (c^j)^a ≤ (c^b)^t := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm j, Nat.mul_comm b]
    exact Nat.pow_le_pow_right hc ht
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt ha)).mp
  rw [Nat.mul_pow, ← Nat.pow_mul r, Nat.mul_comm _ a, Nat.pow_mul r,
    ← Nat.pow_mul m, Nat.mul_comm _ a, Nat.pow_mul m]
  have step := Nat.pow_le_pow_left h t
  rw [Nat.mul_pow] at step
  exact Nat.le_trans (Nat.mul_le_mul_right _ hpow) step

/-- A width-d tensor index is requested if its mark count reaches ηd.
A width-j prefix can survive a scan only if its mark count reaches ηj/2. -/
def count (L : List I) (mark : I → Bool) (a b j : Nat) :=
  (words L j).countP fun w => decide (cutoff (a*j) b ≤ w.countP mark)

theorem word_counts (L : List I) (mark : I → Bool) {a b m r : Nat}
    (ha : 0 < a) (hb : 0 < b) (hm : L.countP (fun x => !mark x) = m)
    (hr : L.countP mark = r) (gap : 16^b * r^a ≤ m^a) (j : Nat) :
    count L mark a b j * 8^j ≤ m^j ∧ count L mark a (2*b) j * 2^j ≤ m^j := by
  have few : r ≤ m := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt ha)).mp
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 16))) gap
  have hgap : 4^(2*b) * r^a ≤ m^a := by rw [Nat.pow_mul]; exact gap
  exact ⟨requested_rows L mark hm hr few (power_gap ha hb (by decide) gap),
    surviving_prefixes L mark hm hr few (power_gap ha (by omega) (by decide) hgap)⟩

/-- At depth j each retained prefix leaves m^(d-j) free entries.
Applying the row map along the next digit costs at most L per free entry. -/
def level (kept : Nat → Nat) (m L d j : Nat) := kept j * m^(d-j) * L

def work (kept : Nat → Nat) (m L d : Nat) :=
  ((List.range d).map (level kept m L d)).sum

private theorem geometric (f : Nat → Nat) (B d : Nat) (h : ∀ j < d, f j * 2^j ≤ B) :
    ((List.range d).map f).sum * 2^d + 2*B ≤ 2*B*2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (fun j hj => h j (by omega))
    have hlast := h d (by omega)
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Nat.pow_succ]
    grind

/-- Sum the level budgets of one scan. Counting every prefix with
nonnegative final score can only overestimate the work. -/
theorem work_bound (kept : Nat → Nat) (m L d : Nat)
    (h : ∀ j < d, kept j * 2^j ≤ m^j) :
    work kept m L d ≤ 2 * (m^d * L) := by
  have step : ∀ j < d, level kept m L d j * 2^j ≤ m^d * L := by
    intro j hj
    unfold level
    rw [Nat.mul_right_comm _ L, Nat.mul_right_comm _ (m^(d-j))]
    have hw := Nat.mul_le_mul_right (m^(d-j)) (h j hj)
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hj)] at hw
    exact Nat.mul_le_mul_right L hw
  have hg := geometric _ _ _ step
  apply Nat.le_of_mul_le_mul_right (c := 2^d) _ (Nat.pow_pos (by decide))
  exact Nat.le_trans (Nat.le_add_right _ _) hg

/-- Separate scans of a length-d word cost at most 2d m^d L in total
under the row-map cost mL used by the earlier marked-row lemma. -/
theorem separate_scans (rows : List I) (mark : I → Bool) {a b m r : Nat}
    (ha : 0 < a) (hb : 0 < b) (hm : rows.countP (fun x => !mark x) = m)
    (hr : rows.countP mark = r) (gap : 16^b * r^a ≤ m^a) (L d : Nat) :
    d * work (count rows mark a (2*b)) m L d ≤ d * (2 * (m^d * L)) := by
  apply Nat.mul_le_mul_left
  exact work_bound _ _ _ _ fun j _ => (word_counts rows mark ha hb hm hr gap j).2

open ThinMatmul.CyclicScans

/-- Multiply scores by a to represent 2/η - 1 and -1 using integers. -/
def score (a b d : Nat) (mark : Nat → Bool) (i : Nat) : Int :=
  (if mark (i % d) then ↑(2*b) else 0) - ↑a

theorem score_total (a b d : Nat) (mark : Nat → Bool) {j : Nat} (hj : j ≤ d) :
    partialSum (score a b d mark) j =
      ↑((List.range j).countP mark * (2*b)) - ↑(a*j) := by
  induction j with
  | zero => simp [partialSum]
  | succ j ih =>
    rw [partialSum, ih (by omega), List.range_succ, List.countP_append, List.countP_singleton]
    unfold score
    rw [Nat.mod_eq_of_lt (by omega : j < d)]
    split <;> simp only [Int.natCast_mul, Int.natCast_add] <;> grind

/-- The scan's score test is the prefix threshold in word_counts. -/
theorem prefix_iff (a b d : Nat) (mark : Nat → Bool) {j : Nat} (hj : j ≤ d)
    (hb : 0 < b) :
    0 ≤ partialSum (score a b d mark) j ↔
    cutoff (a*j) (2*b) ≤ (List.range j).countP mark := by
  rw [score_total a b d mark hj, cutoff_le_iff (by omega)]
  omega

/-- Every requested word passes all prefix tests in at least ηd/2 rotations. -/
theorem integer_coverage (a b d : Nat) (mark : Nat → Bool) (hb : 0 < b)
    (h : cutoff (a*d) b ≤ (List.range d).countP mark) :
    a*d ≤ starts (score a b d mark) d * (2*b) := by
  have high := (cutoff_le_iff hb).mp h
  have cap : ∀ j, score a b d mark j ≤ ↑(2*b) := by
    intro j
    unfold score
    split <;> omega
  have period : ∀ j, score a b d mark (d+j) = score a b d mark j := by
    intro j
    simp [score, Nat.add_mod_left]
  have bound := period_le_starts _ d (by omega) cap period
  rw [score_total _ _ _ _ (Nat.le_refl _), Nat.mul_left_comm _ 2 b, ← Int.natCast_mul] at bound
  omega

/-- Read marks from the word. The score function wraps positions around
the word before reading. -/
def marksOf (w : List I) (mark : I → Bool) (i : Nat) :=
  if h : i < w.length then mark w[i] else false

theorem marks_take (w : List I) (mark : I → Bool) {j : Nat} (hj : j ≤ w.length) :
    (List.range j).countP (marksOf w mark) = (w.take j).countP mark := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < w.length := by omega
    rw [List.range_succ, List.take_succ_eq_append_getElem hj', List.countP_append,
      List.countP_append, ih (by omega)]
    simp [marksOf, hj']

theorem word_coverage (w : List I) (mark : I → Bool) {a b : Nat} (hb : 0 < b)
    (h : cutoff (a*w.length) b ≤ w.countP mark) :
    a*w.length ≤ starts (score a b w.length (marksOf w mark)) w.length * (2*b) := by
  apply integer_coverage _ _ _ _ hb
  rw [marks_take w mark (Nat.le_refl _), List.take_length]
  exact h

/-- Keep a prefix exactly when the score has never been negative. -/
def retained (rows : List I) (mark : I → Bool) (a b j : Nat) :=
  (words rows j).countP fun w => succeeds (score a b j (marksOf w mark)) j 0

theorem retained_le (rows : List I) (mark : I → Bool) {a b : Nat} (hb : 0 < b) (j : Nat) :
    retained rows mark a b j ≤ count rows mark a (2*b) j := by
  apply List.countP_mono_left
  intro w hw h
  have llen := ((mem_words rows w j).mp hw).1
  have final := (succeeds_iff _ _ _).mp h j (Nat.le_refl _)
  simp only [Nat.zero_add] at final
  have marks := (prefix_iff _ _ _ _ (Nat.le_refl _) hb).mp final
  rw [marks_take w mark (by omega), List.take_of_length_le (by omega)] at marks
  exact decide_eq_true marks

/-- Requested row count, coverage and the total budget for scans from
all d starts. Work is charged for each prefix passing every score test. -/
theorem marked_scans (rows : List I) (mark : I → Bool) {a b m r : Nat}
    (ha : 0 < a) (hb : 0 < b) (hm : rows.countP (fun x => !mark x) = m)
    (hr : rows.countP mark = r) (gap : 16^b * r^a ≤ m^a) (L d : Nat) :
    count rows mark a b d * 8^d ≤ m^d ∧
    (∀ w ∈ words rows d, cutoff (a*d) b ≤ w.countP mark →
      a*d ≤ starts (score a b d (marksOf w mark)) d * (2*b)) ∧
    d * work (retained rows mark a b) m L d ≤ d * (2 * (m^d * L)) := by
  refine ⟨(word_counts rows mark ha hb hm hr gap d).1, ?_, ?_⟩
  · intro w hw h
    have llen := ((mem_words rows w d).mp hw).1
    subst d
    exact word_coverage w mark hb h
  · apply Nat.mul_le_mul_left
    apply work_bound
    intro j _
    exact Nat.le_trans (Nat.mul_le_mul_right _ (retained_le rows mark hb j))
      (word_counts rows mark ha hb hm hr gap j).2

example : retained [false,true] id 1 1 2 = 2 := by decide
example : count [false,true] id 1 2 2 = 3 := by decide
example : cutoff 5 2 = 3 := by decide
example : starts (score 1 2 4 (fun i => i == 0 || i == 2)) 4 = 2 := by decide
example : 2 * work (fun j => if j = 0 then 1 else 8) 16 1 2 = 768 := by decide

end ThinMatmul.ScanCost

