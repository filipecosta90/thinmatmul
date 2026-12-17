import ThinMatmul.ScanCircuit
import ThinMatmul.MarkedRows

/-!
# Weighted words and shared cyclic scans, Lemma A.1

Scores belong to a linearly ordered commutative ring. Only comparisons
of partial sums enter the algorithm. An order-preserving exponential is
used exclusively for counting words, so the computation never evaluates
weights or logarithms.
-/

namespace ThinMatmul.WeightedScan
open Lean.Grind Std ThinMatmul.CyclicScans ThinMatmul.WeightedRows
open ThinMatmul.ScanCircuit (turn turn_length)
attribute [local instance] Semiring.natCast

universe v
variable {I : Type} {A : Type v} [CommRing A]
variable (s : I → A)

def value (x : List I) := (x.map s).sum

def stream (x : List I) (i : Nat) : A :=
  if h : i % x.length < x.length then s x[i % x.length] else 0

private theorem sum_concat (xs : List A) (x : A) : (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp [AddCommMonoid.zero_add, AddCommMonoid.add_zero]
  | cons a xs ih => rw [List.cons_append, List.sum_cons, ih, List.sum_cons, Semiring.add_assoc]

theorem total (x : List I) : partialSum (stream s x) x.length = value s x := by
  suffices h : ∀ n ≤ x.length, partialSum (stream s x) n = value s (x.take n) by
    simpa using h x.length (Nat.le_refl _)
  intro n
  induction n with
  | zero => simp [partialSum, value]
  | succ n ih =>
    intro h
    rw [partialSum, ih (by omega), List.take_succ_eq_append_getElem (by omega)]
    have lt : n < x.length := h
    simp only [value, List.map_append, List.map_singleton, sum_concat, stream,
      Nat.mod_eq_of_lt lt, dite_eq_left lt]

private theorem prefix_eq (u t : Nat → A) (k : Nat) (h : ∀ j < k, u j = t j) :
    partialSum u k = partialSum t k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [partialSum, partialSum, ih (fun j h' => h j (by omega)), h _ (by omega)]

private theorem turn_index (w : List I) {i j : Nat} (hi : i < w.length) (hj : j < w.length) :
    (turn i w)[j]'(by simpa using hj) = w[(i+j)%w.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases h : j < (w.drop i).length
  · have hl : i+j < w.length := by simp at h; omega
    simp only [turn, List.getElem_append_left h, List.getElem_drop, Nat.mod_eq_of_lt hl]
  · have hh : (w.drop i).length ≤ j := by omega
    simp only [List.length_drop] at h
    have eq : (i+j)%w.length = j - (w.drop i).length := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), List.length_drop]
      omega
    simp only [turn, List.getElem_append_right hh, List.getElem_take, eq]

variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

structure Exponential (A : Type v) [CommRing A] [LE A] where
  e : A → A
  zero : e 0 = 1
  add : ∀ x y, e (x+y) = e x * e y
  mono : ∀ {x y}, x ≤ y → e x ≤ e y
  nonneg : ∀ x, 0 ≤ e x

variable (E : Exponential A)

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem weight_eq (x : List I) :
    weight (E.e ∘ s) x = E.e (value s x) := by
  induction x with
  | nil => simp [value, weight, E.zero]
  | cons a x ih =>
    change E.e (s a) * weight (E.e ∘ s) x = E.e (s a + value s x)
    rw [ih, E.add]

def mass (rows : List I) := (rows.map (E.e ∘ s)).sum

theorem mass_nonneg (rows : List I) : 0 ≤ mass s E rows := by
  induction rows with
  | nil => exact Std.le_refl _
  | cons a l ih =>
    change 0 ≤ E.e (s a) + mass s E l
    have := E.nonneg (s a)
    grind

def requested [DecidableLE A] (rows : List I) (γ : A) (d : Nat) :=
  (words rows d).filter fun x => decide ((d:A)*γ ≤ value s x)

theorem count [DecidableLE A] (rows : List I) (γ : A) (d : Nat) :
    ((requested s rows γ d).length : A) * E.e ((d:A)*γ) ≤ mass s E rows ^ d := by
  rw [requested, ← List.countP_eq_length_filter]
  apply count_by_weight (E.e ∘ s) (fun i => E.nonneg (s i))
  intro x _ h
  rw [weight_eq]
  exact E.mono (of_decide_eq_true h)

/-- If each chosen word has nonnegative score, the weight bound W ≤ m/2
leaves at most (m/2)^d choices. -/
theorem few (rows : List I) {m : Nat} (hm : mass s E rows * 2 ≤ (m:A))
    (d : Nat) (keep : List I → Bool)
    (good : ∀ x ∈ words rows d, keep x → 0 ≤ value s x) :
    ((words rows d).filter keep).length * 2^d ≤ m^d := by
  rw [← List.countP_eq_length_filter]
  have f : (((words rows d).countP keep : Nat) : A) * 1 ≤ mass s E rows ^ d := by
    apply count_by_weight (E.e ∘ s) (fun i => E.nonneg (s i))
    intro x hx h
    rw [weight_eq, ← E.zero]
    exact E.mono (good x hx h)
  rw [Semiring.mul_one] at f
  apply OrderedRing.le_of_natCast_le_natCast (R := A)
  rw [Semiring.natCast_mul, Semiring.natCast_pow, Semiring.natCast_pow,
    ← Semiring.ofNat_eq_natCast 2]
  refine Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right f ?_) ?_
  · rw [Semiring.ofNat_eq_natCast 2, ← Semiring.natCast_pow]
    exact OrderedRing.natCast_nonneg
  clear f good keep
  induction d with
  | zero => simp only [Semiring.pow_zero, Semiring.one_mul]; exact Std.le_refl _
  | succ d ih =>
    have a := OrderedRing.mul_le_mul_of_nonneg_right ih
      (OrderedRing.mul_nonneg (mass_nonneg s E rows) (by grind : (0:A) ≤ 2))
    have b := OrderedRing.mul_le_mul_of_nonneg_left hm
      (show (0:A) ≤ (m:A)^d by rw [← Semiring.natCast_pow]; exact OrderedRing.natCast_nonneg)
    simp only [Semiring.pow_succ]
    grind

variable [DecidableLE A]

def mask (x : List I) := succeeds (stream s x) x.length

def keep (x : List I) := mask s x 0

theorem keep_nonneg {x : List I} (h : keep s x) : 0 ≤ value s x := by
  have h' := (succeeds_iff _ _ _).mp h x.length (Nat.le_refl _)
  simpa only [Nat.zero_add, total] using h'

theorem keep_prev (p : List I) (i : I) (h : keep s (p++[i])) : keep s p := by
  apply (succeeds_iff _ _ _).mpr
  intro k hk
  have h' := (succeeds_iff _ _ _).mp h k (by simp; omega)
  refine Std.le_trans h' (Std.le_of_eq (prefix_eq _ _ k ?_))
  intro j hj
  have hj' : j < p.length := by omega
  have hj'' : j < (p++[i]).length := by simp; omega
  simp only [stream, Nat.zero_add, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hj'',
    dite_eq_left hj', dite_eq_left hj'', List.getElem_append_left hj']

theorem turn_keep (w : List I) {i : Nat} (hi : i < w.length) (h : mask s w i) :
    keep s (turn i w) := by
  unfold keep mask
  rw [turn_length, succeeds_iff]
  intro k hk
  have h' := (succeeds_iff _ _ _).mp h k hk
  refine Std.le_trans h' (Std.le_of_eq (prefix_eq _ _ k ?_))
  intro j hj
  have hj' : j < w.length := by omega
  have ht : j < (turn i w).length := by simpa using hj'
  have hm : (i+j)%w.length < w.length := Nat.mod_lt _ (by omega)
  simp only [stream, Nat.zero_add, Nat.mod_eq_of_lt ht, dite_eq_left ht, dite_eq_left hm,
    turn_index w hi hj']

theorem coverage {γ R : A} (hR : 0 < R) (cap : ∀ i, s i ≤ R) (x : List I)
    (high : (x.length:A)*γ ≤ value s x) :
    (x.length:A)*γ ≤ (((List.range x.length).countP (mask s x) : Nat) : A)*R := by
  apply shared_scans (stream s x) x.length hR
  · intro j
    unfold stream
    split
    · apply cap
    · exact Std.le_of_lt hR
  · intro j
    simp [stream, Nat.add_mod_left]
  · rwa [total]

end ThinMatmul.WeightedScan
