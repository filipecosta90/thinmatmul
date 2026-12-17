import ThinMatmul.GradedExpansionCost

/-!
# Grade windows and the short expansion

An active sequence has a centered grade and a half-width. Between
unstored positions the grade rises by the number of changes assigned
to it. The sequences can overlap, and different slots may have
different centering constants. The resulting bound charges each
sequence twice its half-width and allows t further changes on the
last step of the path.
-/

namespace ThinMatmul.GradedExpansion
open Lean.Grind Std
attribute [local instance] Semiring.natCast

universe u v
variable {K : Type u} {S : Type} {t P n x : Nat}
variable {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [OrderedRing A]

structure Window (p : Plan K S t P) (A : Type v) [CommRing A] [LE A] where
  lo : Nat
  hi : Nat
  width : A
  positive : 0 ≤ width
  grade : Nat → S → A
  assigned : Nat → S → Move P → Nat
  inside : ∀ j s, lo ≤ j → j ≤ hi → ¬p.stored j s →
    -width ≤ grade j s ∧ grade j s ≤ width
  increment : ∀ j s e, e ∈ p.edges j s → lo ≤ j → j+1 ≤ hi →
    ¬p.stored (j+1) s → ¬p.stored j (p.prev j s e) →
    grade j (p.prev j s e) = grade (j+1) s + (assigned j s e : A)

namespace Window
variable {p : Plan K S t P} (w : Window p A)

/-- Entering an interval starts with zero progress. After leaving it,
the full width is available to the accounting, even if the last grade
was below its upper endpoint. -/
def progress (j : Nat) (s : S) : A :=
  if j < w.lo then 2*w.width else if w.hi < j then 0 else w.grade j s + w.width

def charge (j : Nat) (s : S) (e : Move P) : Nat :=
  if w.lo ≤ j ∧ j+1 ≤ w.hi then w.assigned j s e else 0

theorem bounds (j : Nat) (s : S) (live : ¬p.stored j s) :
    0 ≤ w.progress j s ∧ w.progress j s ≤ 2*w.width := by
  have width := w.positive
  unfold progress
  split
  · grind
  split
  · grind
  have := w.inside j s (by omega) (by omega) live
  grind

theorem step (j : Nat) (s : S) (e : Move P) (he : e ∈ p.edges j s)
    (live : ¬p.stored (j+1) s) (next : ¬p.stored j (p.prev j s e)) :
    w.progress (j+1) s + (w.charge j s e:A) ≤ w.progress j (p.prev j s e) := by
  have a := w.bounds _ _ live
  have b := w.bounds _ _ next
  unfold charge
  split
  · rename_i fit
    have inc := w.increment j s e he fit.1 fit.2 live next
    simp only [progress, show ¬j < w.lo by omega, show ¬j+1 < w.lo by omega,
      show ¬w.hi < j by omega, show ¬w.hi < j+1 by omega, ite_false]
    grind
  · rw [Semiring.natCast_zero, Semiring.add_zero]
    by_cases low : j < w.lo
    · conv => rhs; rw [progress, ite_eq_left low]
      exact a.2
    · have high : w.hi < j+1 := by omega
      rw [progress, ite_eq_right (show ¬j+1 < w.lo by omega), ite_eq_left high]
      exact b.1

end Window

namespace Plan
variable (p : Plan K S t P) (ws : List (Window p A))

def potential (j : Nat) (s : S) := (ws.map (fun w => w.progress j s)).sum

def capacity := 2 * (ws.map Window.width).sum

def charged (j : Nat) (s : S) (e : Move P) := (ws.map (fun w => w.charge j s e)).sum

/-- Every nondefault factor choice on a step between unstored positions
belongs to a tracked sequence. No disjointness of intervals is required. -/
def Tracks : Prop := ∀ j s e, e ∈ p.edges j s →
  ¬p.stored (j+1) s → ¬p.stored j (p.prev j s e) → changes e ≤ p.charged ws j s e

theorem potential_range (j : Nat) (s : S) (live : ¬p.stored j s) :
    0 ≤ p.potential ws j s ∧ p.potential ws j s ≤ p.capacity ws := by
  induction ws with
  | nil => simp [potential, capacity, Semiring.mul_zero, Std.le_refl]
  | cons w ws ih =>
    have b := w.bounds _ _ live
    simp only [potential, capacity, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem potential_step (j : Nat) (s : S) (e : Move P) (he : e ∈ p.edges j s)
    (live : ¬p.stored (j+1) s) (next : ¬p.stored j (p.prev j s e)) :
    p.potential ws (j+1) s + (p.charged ws j s e:A) ≤ p.potential ws j (p.prev j s e) := by
  induction ws with
  | nil => simp [potential, charged, Semiring.natCast_zero, Semiring.add_zero, Std.le_refl]
  | cons w ws ih =>
    have h := w.step _ _ _ he live next
    simp only [potential, charged, List.map_cons, List.sum_cons, Semiring.natCast_add] at ih ⊢
    grind

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
private theorem max_bound (f : Move P → Nat) (l : List (Move P)) (a b : A)
    (base : a ≤ b) (h : ∀ e ∈ l, a + (f e:A) ≤ b) :
    a + (maximum f l:A) ≤ b := by
  induction l with
  | nil => simpa only [maximum, List.map_nil, List.foldr_nil, Semiring.natCast_zero,
      Semiring.add_zero] using base
  | cons e l ih =>
    change a + ((max (f e) (maximum f l):Nat):A) ≤ b
    by_cases z : f e ≤ maximum f l
    · rw [Nat.max_eq_right z]
      exact ih fun i hi => h i (List.mem_cons_of_mem e hi)
    · rw [Nat.max_eq_left (by omega)]
      exact h e List.mem_cons_self

theorem spend_stored (j : Nat) (s : S) (stop : p.stored j s) : p.spend j s = 0 := by
  cases j <;> simp [spend, stop]

theorem spend_le (tracks : p.Tracks ws) (n : Nat) (s : S) :
    (p.spend n s:A) ≤ p.capacity ws + (t:A) := by
  have pos : (0:A) ≤ (t:A) := OrderedRing.natCast_nonneg
  by_cases stop : p.stored n s
  · rw [spend_stored p n s stop, Semiring.natCast_zero]
    have nonneg : 0 ≤ p.capacity ws := by
      clear tracks
      induction ws with
      | nil => simp [capacity, Semiring.mul_zero, Std.le_refl]
      | cons w ws ih =>
        have := w.positive
        simp only [capacity, List.map_cons, List.sum_cons] at ih ⊢
        grind
    grind
  suffices bound : p.potential ws n s + (p.spend n s:A) ≤ p.capacity ws + (t:A) by
    have := (p.potential_range ws n s stop).1
    grind
  induction n generalizing s with
  | zero =>
    have := (p.potential_range ws 0 s stop).2
    rw [spend, Semiring.natCast_zero, Semiring.add_zero]
    grind
  | succ j ih =>
    have up := (p.potential_range ws (j+1) s stop).2
    rw [spend, ite_eq_right stop]
    apply max_bound _ _ _ _ (by grind)
    intro e he
    rw [Semiring.natCast_add]
    by_cases last : p.stored j (p.prev j s e)
    · rw [spend_stored _ _ _ last, Semiring.natCast_zero]
      have := OrderedRing.natCast_le_natCast_of_le (R := A) _ _ (p.changes_le j s e he)
      grind
    · have step := p.potential_step ws j s e he stop last
      have lower := OrderedRing.natCast_le_natCast_of_le (R := A) _ _ (tracks j s e he stop last)
      have next := ih _ last
      grind

/-- Every first form expands into a short list of stored slots or
entries. If H bounds twice the sum of cutoffs plus t, the list has
at most 2^t * x^H terms for any positive x ≥ 2nP. -/
theorem sparse_expansion [CommRing K] (tracks : p.Tracks ws)
    {H : Nat} (cap : p.capacity ws + (t:A) ≤ (H:A))
    (hx : 0 < x) (fit : 2*(n*P) ≤ x) (s : S) :
    (p.expand n s).length ≤ 2^t * x^H ∧
    (∀ z ∈ p.expand n s, z.depth = 0 ∨ p.stored z.depth z.slot) ∧
    ∀ (v : S → K) (cache : Nat → S → K),
      (∀ i r, i = 0 ∨ p.stored i r → cache i r = p.eval v i r) →
      sumOn (p.expand n s) (fun z => z.coeff * cache z.depth z.slot) = p.eval v n s := by
  have small : p.spend n s ≤ H := OrderedRing.le_of_natCast_le_natCast _ _
    (Std.le_trans (p.spend_le ws tracks n s) cap)
  exact ⟨Nat.le_trans (p.path_count hx fit s)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx small)),
    p.stops n s, fun v cache ok => p.read_stops v cache ok n s⟩

end Plan
end ThinMatmul.GradedExpansion
