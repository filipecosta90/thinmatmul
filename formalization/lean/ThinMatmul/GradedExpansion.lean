import ThinMatmul.WeightedRows

/-!
# Stopping the expansion of a graded map, the companion and Appendix H

At one backward step each of t factors either follows its default
edge or uses one of P alternative edges. An admissibility test can
omit unavailable choices. A stored slot ends the expansion, and a
term carries its depth, slot and coefficient. This file constructs
the list and proves the resulting linear identity.
-/

namespace ThinMatmul.GradedExpansion
open Lean.Grind ThinMatmul.WeightedRows
universe u v
variable {K : Type u} {S : Type} {t P n : Nat}

abbrev Move (P : Nat) := List (Option (Fin P))

def changes (e : Move P) := e.countP Option.isSome

structure Plan (K : Type u) (S : Type) (t P : Nat) where
  stored : Nat → S → Bool
  allow : Nat → S → Move P → Bool
  prev : Nat → S → Move P → S
  mul : Nat → S → Move P → K

structure Term (K : Type u) (S : Type) where
  depth : Nat
  slot : S
  coeff : K

def extend [CommRing K] (a : K) (z : Term K S) : Term K S :=
  {z with coeff := a*z.coeff}

namespace Plan
variable (p : Plan K S t P)

def letters (P : Nat) := none :: (List.finRange P).map some

def edges (j : Nat) (s : S) : List (Move P) :=
  (words (letters P) t).filter (p.allow j s)

theorem changes_le (j : Nat) (s : S) (e : Move P) (he : e ∈ p.edges j s) :
    changes e ≤ t := by
  have len := ((mem_words _ _ _).mp (List.mem_filter.mp he).1).1
  exact Nat.le_trans List.countP_le_length (Nat.le_of_eq len)

def maximum (f : Move P → Nat) (l : List (Move P)) := (l.map f).foldr Nat.max 0

theorem le_maximum (f : Move P → Nat) (l : List (Move P)) (e : Move P) (he : e ∈ l) :
    f e ≤ maximum f l := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    change f e ≤ max (f a) (maximum f l)
    rcases List.mem_cons.mp he with h | h
    · rw [h]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maximum_le (f : Move P → Nat) (l : List (Move P)) (k : Nat)
    (h : ∀ e ∈ l, f e ≤ k) : maximum f l ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change max (f a) (maximum f l) ≤ k
    exact Nat.max_le.mpr ⟨h a List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem a he)⟩

/-- Maximum number of nondefault factor choices before the first stop. -/
def spend : Nat → S → Nat
  | 0, _ => 0
  | j+1, s => if p.stored (j+1) s then 0 else
      maximum (fun e => changes e + spend j (p.prev j s e)) (p.edges j s)

theorem spend_step (j : Nat) (s : S) (live : ¬p.stored (j+1) s) (e : Move P)
    (he : e ∈ p.edges j s) :
    changes e + p.spend j (p.prev j s e) ≤ p.spend (j+1) s := by
  rw [spend, ite_eq_right live]
  exact le_maximum (fun a => changes a + p.spend j (p.prev j s a)) _ _ he

variable [CommRing K]

def sumOn {T : Type v} (l : List T) (f : T → K) := (l.map f).sum

@[simp] theorem sumOn_nil {T : Type v} (f : T → K) : sumOn [] f = 0 := rfl
@[simp] theorem sumOn_cons {T : Type v} (a : T) (l : List T) (f : T → K) :
    sumOn (a::l) f = f a + sumOn l f := rfl

def eval (x : S → K) : Nat → S → K
  | 0, s => x s
  | j+1, s => sumOn (p.edges j s) fun e => p.mul j s e * eval x j (p.prev j s e)

def expand : Nat → S → List (Term K S)
  | 0, s => [⟨0,s,1⟩]
  | j+1, s => if p.stored (j+1) s then [⟨j+1,s,1⟩] else
      (p.edges j s).flatMap fun e => (expand j (p.prev j s e)).map (extend (p.mul j s e))

theorem stops (n : Nat) (s : S) (z : Term K S) (hz : z ∈ p.expand n s) :
    z.depth = 0 ∨ p.stored z.depth z.slot := by
  induction n generalizing s z with
  | zero => simp only [expand, List.mem_singleton] at hz; subst z; exact .inl rfl
  | succ n ih =>
    rw [expand] at hz
    split at hz
    · rename_i stop
      simp only [List.mem_singleton] at hz
      subst z
      exact .inr stop
    · obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
      exact ih _ y hy

private theorem append_sum {T : Type v} (l r : List T) (f : T → K) :
    sumOn (l++r) f = sumOn l f + sumOn r f := by
  induction l with
  | nil => simp [AddCommMonoid.zero_add]
  | cons a l ih =>
    rw [List.cons_append, sumOn_cons, ih, sumOn_cons, Semiring.add_assoc]

private theorem extend_sum (a : K) (l : List (Term K S)) (f : Nat → S → K) :
    sumOn (l.map (extend a)) (fun z => z.coeff * f z.depth z.slot) =
      a * sumOn l (fun z => z.coeff * f z.depth z.slot) := by
  induction l with
  | nil => simp [Semiring.mul_zero]
  | cons z l ih =>
    rw [List.map_cons, sumOn_cons, ih, sumOn_cons, Semiring.left_distrib]
    simp only [extend, Semiring.mul_assoc]

theorem expand_eq (x : S → K) (n : Nat) (s : S) :
    sumOn (p.expand n s) (fun z => z.coeff * p.eval x z.depth z.slot) = p.eval x n s := by
  induction n generalizing s with
  | zero => simp [expand, Semiring.one_mul, Semiring.add_zero]
  | succ n ih =>
    rw [expand]
    split
    · simp [Semiring.one_mul, Semiring.add_zero]
    · rw [eval]
      generalize p.edges n s = l
      induction l with
      | nil => rfl
      | cons e l step =>
        rw [List.flatMap_cons, append_sum, extend_sum, ih, step, sumOn_cons]

/-- A cache that is correct only at entries and stored slots suffices. -/
theorem read_stops (x : S → K) (cache : Nat → S → K)
    (correct : ∀ i s, i = 0 ∨ p.stored i s → cache i s = p.eval x i s)
    (n : Nat) (s : S) :
    sumOn (p.expand n s) (fun z => z.coeff * cache z.depth z.slot) = p.eval x n s := by
  refine Eq.trans ?_ (p.expand_eq x n s)
  unfold sumOn
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  rw [correct _ _ (p.stops n s z hz)]

end Plan
end ThinMatmul.GradedExpansion
