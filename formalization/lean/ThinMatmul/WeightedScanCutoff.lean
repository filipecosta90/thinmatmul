import ThinMatmul.WeightedScan

/-!
# The two cutoff tests in the short-list construction

Here z is the centered grade divided by nτ. Given the two exponential
moment bounds, the calculation includes the score shift, the test at
3tγ, the number of additional forms, and evaluation of both lists on
a batch of arrays. Power one uses the base network directly and does
not require a small total weight.
-/

namespace ThinMatmul.WeightedScan.Cutoff
open Lean.Grind Std ThinMatmul.WeightedRows
open ThinMatmul.ScanCircuit (matrix coeff tensor tensor_expansion matrix_apply lookup lookup_map sumOn)
open ThinMatmul.Transpose (Network)
attribute [local instance] Semiring.natCast

universe u v
variable {I J : Type} {A : Type v} [CommRing A]
variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
variable {K : Type u} [CommRing K] {t B L : Nat}

def signed (z : I → A) (b : Bool) (i : I) := if b then z i else -z i

def score (z : I → A) (γ : A) (b : Bool) (i : I) := signed z b i - 2*γ

def high (z : I → A) (γ : A) (t : Nat) (x : List I) : Prop :=
  3*(t:A)*γ ≤ value z x ∨ value z x ≤ -(3*(t:A)*γ)

variable (z : I → A) (γ : A)

omit [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem score_sum (b : Bool) (x : List I) :
    value (score z γ b) x =
      (if b then value z x else -value z x) - (x.length:A)*(2*γ) := by
  induction x with
  | nil => simp [value]; split <;> grind
  | cons a x ih =>
    change score z γ b a + value (score z γ b) x =
      (if b then z a + value z x else -(z a + value z x)) - ((x.length+1 : Nat):A)*(2*γ)
    rw [ih, Semiring.natCast_succ]
    unfold score signed
    split <;> grind

theorem high_iff (x : List I) (len : x.length = t) :
    high z γ t x ↔
      (t:A)*γ ≤ value (score z γ true) x ∨ (t:A)*γ ≤ value (score z γ false) x := by
  rw [score_sum, score_sum, len]
  simp only [high, ite_true, Bool.false_eq_true, ite_false]
  grind

variable (E : Exponential A)

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem shifted_mass (rows : List I) (b : Bool) :
    mass (score z γ b) E rows = mass (signed z b) E rows * E.e (-(2*γ)) := by
  induction rows with
  | nil => exact (Semiring.zero_mul _).symm
  | cons i l ih =>
    change E.e (score z γ b i) + mass (score z γ b) E l =
      (E.e (signed z b i) + mass (signed z b) E l) * E.e (-(2*γ))
    rw [ih, show score z γ b i = signed z b i + -(2*γ) by unfold score; grind,
      E.add, Semiring.right_distrib]

theorem mass_bound (rows : List I) (b : Bool)
    (moment : mass (signed z b) E rows ≤ (rows.length:A) * E.e γ) :
    mass (score z γ b) E rows ≤ (rows.length:A) * E.e (-γ) := by
  rw [shifted_mass]
  have h := OrderedRing.mul_le_mul_of_nonneg_right moment (E.nonneg (-(2*γ)))
  rwa [Semiring.mul_assoc, ← E.add, show γ + -(2*γ) = -γ by grind] at h

private theorem pow_bound {a b : A} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  suffices h' : 0 ≤ a^n ∧ a^n ≤ b^n from h'.2
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; exact ⟨Std.le_of_lt OrderedRing.zero_lt_one, Std.le_refl _⟩
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    exact ⟨OrderedRing.mul_nonneg ih.1 ha,
      Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left h ih.1)
        (OrderedRing.mul_le_mul_of_nonneg_right ih.2 (Std.le_trans ha h))⟩

variable [DecidableLE A]

def stored (rows : List I) (t : Nat) :=
  requested (score z γ true) rows γ t ++ requested (score z γ false) rows γ t

theorem stored_iff (rows : List I) (x : List I) :
    x ∈ stored z γ rows t ↔ x ∈ words rows t ∧ high z γ t x := by
  simp only [stored, requested, List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases hx : x ∈ words rows t
  · rw [high_iff _ _ _ ((mem_words _ _ _).mp hx).1]; simp only [hx, true_and]
  · simp only [hx, false_and, or_self]

theorem stored_count (rows : List I) (t : Nat)
    (moment : ∀ b, mass (signed z b) E rows ≤ (rows.length:A) * E.e γ) :
    ((stored z γ rows t).length:A) * E.e ((t:A)*γ) ≤
      2 * ((rows.length:A)*E.e (-γ))^t := by
  have f (b : Bool) := Std.le_trans (count (score z γ b) E rows γ t)
    (pow_bound (mass_nonneg _ _ _) (mass_bound z γ E rows b (moment b)) t)
  rw [stored, List.length_append, Semiring.natCast_add, Semiring.right_distrib]
  have ht := f true
  have hf := f false
  grind

variable (N : Network K J I) {R : A} (c : Code K γ R t)

section Execution
variable [DecidableEq I] [DecidableEq J]

def direct (X : Fin B → List J → K) : Fin B → List I → K :=
  let table := (List.finRange B).map fun j => (j, N.eval (fun i => X j [i]))
  fun j x =>
    match x with
    | [r] => lookup j (fun _ => 0) table r
    | _ => 0

theorem direct_correct (X : Fin B → List J → K) (j : Fin B) (x : List I) (len : x.length = 1) :
    direct N X j x =
      sumOn (words N.inputs.entries 1) (fun y => coeff (matrix N) x y * X j y) := by
  have h := tensor_expansion N.inputs.entries (matrix N) x (X j)
  rw [len] at h
  rw [← h]
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [direct]
  rw [lookup_map _ (fun j => N.eval (fun i => X j [i])) _ (List.mem_finRange _),
    matrix_apply]
  rfl

def evaluate (X : Fin B → List J → K) : Fin B → List I → K :=
  if t = 1 then direct N X else
    let positive := allBatches N (score z γ true) c X
    let negative := allBatches N (score z γ false) c X
    fun i x => if (t:A)*γ ≤ value (score z γ true) x then positive i x else negative i x

theorem evaluate_correct (hR : 0 < R) (cap : ∀ b i, score z γ b i ≤ R)
    (X : Fin B → List J → K) (i : Fin B) (x : List I) (len : x.length = t)
    (need : high z γ t x) :
    evaluate z γ N c X i x =
      sumOn (words N.inputs.entries t) (fun y => coeff (matrix N) x y * X i y) := by
  unfold evaluate
  split
  · rename_i ht1
    rw [ht1]
    exact direct_correct N X i x (len.trans ht1)
  · dsimp only
    split
    · exact allBatches_correct N _ c hR (cap true) X i x len ‹_›
    · exact allBatches_correct N _ c hR (cap false) X i x len
        (((high_iff _ _ _ len).mp need).resolve_left ‹_›)

end Execution

def cost (B : Nat) :=
  if t = 1 then N.cost*B else
    allCost N (score z γ true) c B + allCost N (score z γ false) c B

theorem cost_bound (pos : 0 < γ) (hγ : γ ≤ R) (ht : 0 < t)
    (moment : ∀ b, mass (signed z b) E N.outputs.entries ≤ (N.outputs.size:A) * E.e γ)
    (few : 1 < t → (N.outputs.size:A) * E.e (-γ) * 2 ≤ (N.inputs.size:A))
    (hL : 0 < L) (base : N.cost ≤ N.inputs.size * L) (many : t ≤ B) :
    (cost z γ N c B : A) * γ ≤ ((2*100*16*2305*B*N.inputs.size^t*L : Nat) : A)*R := by
  unfold cost
  split
  · rename_i ht1
    have e : N.cost*B ≤ 2*100*16*2305*B*N.inputs.size^t*L := by
      rw [ht1, Nat.pow_one]
      apply Nat.le_trans (Nat.mul_le_mul_right _ base)
      grind
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hγ OrderedRing.natCast_nonneg)
      (OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le _ _ e)
        (Std.le_trans (Std.le_of_lt pos) hγ))
  · have bound (b : Bool) := Std.le_trans
      (OrderedRing.mul_le_mul_of_nonneg_right (mass_bound z γ E _ b (moment b)) (by grind : (0:A) ≤ 2))
      (few (by omega))
    have plus := cost_le N (score z γ true) c E pos (bound true) hL base many
    have minus := cost_le N (score z γ false) c E pos (bound false) hL base many
    rw [Semiring.natCast_add, Semiring.right_distrib]
    rw [show 2*100*16*2305*B*N.inputs.size^t*L =
        100*16*2305*B*N.inputs.size^t*L + 100*16*2305*B*N.inputs.size^t*L by grind,
      Semiring.natCast_add, Semiring.right_distrib]
    exact OrderedAdd.add_le_add plus minus

/-- One step of Appendix F, with the normalized input z = Z/(nτ).
The moment hypothesis is precisely the two one-factor estimates,
summed over all slots at that step. For t=1 no small-mass hypothesis
is needed. The count and work bounds apply to the union of both signs. -/
theorem cutoff_test [DecidableEq I] [DecidableEq J]
    (pos : 0 < γ) (hγ : γ ≤ R) (cap : ∀ b i, score z γ b i ≤ R) (ht : 0 < t)
    (moment : ∀ b, mass (signed z b) E N.outputs.entries ≤ (N.outputs.size:A) * E.e γ)
    (few : 1 < t → (N.outputs.size:A) * E.e (-γ) * 2 ≤ (N.inputs.size:A))
    (hL : 0 < L) (base : N.cost ≤ N.inputs.size * L) :
    ((stored z γ N.outputs.entries t).length:A) * E.e ((t:A)*γ) ≤
      2 * ((N.outputs.size:A)*E.e (-γ))^t ∧
    ∃ c : Code K γ R t, ∀ B ≥ t,
      (cost z γ N c B : A)*γ ≤ ((2*100*16*2305*B*N.inputs.size^t*L : Nat) : A)*R ∧
      ∀ (X : Fin B → List J → K) (i : Fin B) (x : List I), x.length = t →
        high z γ t x → evaluate z γ N c X i x =
          sumOn (words N.inputs.entries t) (fun y => coeff (matrix N) x y * X i y) := by
  obtain ⟨code⟩ := construct (K := K) pos hγ ht
  exact ⟨stored_count z γ E _ t moment, code, fun _ many =>
    ⟨cost_bound z γ E N code pos hγ ht moment few hL base many,
      evaluate_correct z γ N code (Std.lt_of_lt_of_le pos hγ) cap⟩⟩

end ThinMatmul.WeightedScan.Cutoff
